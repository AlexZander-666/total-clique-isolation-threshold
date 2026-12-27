import Defs43

/-! Deletion in Mathlib and the common two-edge cut condition. -/

open SimpleGraph Finset
open scoped Classical

namespace Isolation43
variable {V : Type*} {G : SimpleGraph V} {x y u v : V}

/-- A crossing is oriented from the specified part to its complement. -/
def Cross (G : SimpleGraph V) (P : V → Prop) (x y : V) : Prop :=
  P x ∧ ¬ P y ∧ G.Adj x y

/-- Every proper nonempty part has two distinct oriented crossings. -/
def TwoCuts (G : SimpleGraph V) : Prop :=
  ∀ (P : V → Prop), (∃ x, P x) → (∃ y, ¬ P y) →
    ∃ a b c d, Cross G P a b ∧ Cross G P c d ∧ ¬ (a = c ∧ b = d)

theorem reachable_closed (r : G.Reachable x y) (P : V → Prop)
    (step : ∀ ⦃a b⦄, G.Adj a b → P a → P b) : P x → P y :=
  Relation.ReflTransGen.head_induction_on
    (motive := fun a _ ↦ P a → P y) ((reachable_iff_reflTransGen x y).mp r)
    id (fun h _ ih ↦ ih ∘ step h)

theorem exists_cross (hc : G.Connected) (P : V → Prop) (hi : ∃ a, P a) (ho : ∃ b, ¬ P b) :
    ∃ a b, Cross G P a b :=
  let ⟨a, ha⟩ := hi
  let ⟨b, hb⟩ := ho
  Classical.byContradiction fun no ↦
    hb (reachable_closed (hc a b) P
      (fun s t h hs ↦ Classical.byContradiction fun ht ↦ no ⟨s, t, hs, ht, h⟩) ha)

theorem EdgeOK.twoCuts (h : EdgeOK G) : TwoCuts G :=
  fun P hi ho ↦
    let ⟨a, b, h₁⟩ := exists_cross h.1 P hi ho
    let ⟨c, d, hc, hd, h₂⟩ := exists_cross (h.2 h₁.2.2) P hi ho
    let hcd := deleteEdges_adj.mp h₂
    ⟨a, b, c, d, h₁, ⟨hc, hd, hcd.1⟩, fun e ↦
      hcd.2 (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr (Or.inl ⟨e.1.symm, e.2.symm⟩)))⟩

theorem third_vertex [Fintype V] (hn : 2 < Fintype.card V) (u v : V) :
    ∃ z, z ≠ u ∧ z ≠ v :=
  have hlt : ({u, v} : Finset V).card < (univ : Finset V).card :=
    (card_le_two.trans_lt hn).trans_eq card_univ.symm
  let ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  ⟨z, fun e ↦ hz (mem_insert.mpr (Or.inl e)),
    fun e ↦ hz (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))⟩

/-- Deleting u or v removes every incidence of the edge uv. -/
theorem reach_without_edge {p : V} (ep : p = u ∨ p = v)
    (hc : (G.induce {w | w ≠ p}).Connected) (hx : x ≠ p) (hy : y ≠ p) :
    (G.deleteEdges {s(u, v)}).Reachable x y :=
  let f : (G.induce {w | w ≠ p}) →g G.deleteEdges {s(u, v)} :=
    ⟨Subtype.val, fun {a b} h ↦ deleteEdges_adj.mpr ⟨induce_adj.mp h, fun he ↦
      have e := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)
      have ha : a.val ≠ p := a.property
      have hb : b.val ≠ p := b.property
      show False by grind⟩⟩
  (hc ⟨x, hx⟩ ⟨y, hy⟩).map f

theorem VertexOK.edgeOK [Fintype V] (h : VertexOK G) (hn : 2 < Fintype.card V) :
    EdgeOK G :=
  ⟨h.1, fun u v huv ↦
    let ⟨z, hzu, hzv⟩ := third_vertex hn u v
    (connected_iff_exists_forall_reachable _).mpr ⟨z, fun w ↦
      if hwu : w = u then
        reach_without_edge (Or.inr rfl) (h.2 v) hzv (hwu.symm ▸ huv.ne)
      else
        reach_without_edge (Or.inl rfl) (h.2 u) hzu hwu⟩⟩

theorem vertexOK_of_deletions [Fintype V] (hn : 2 < Fintype.card V)
    (h : ∀ p : V, (G.induce {w | w ≠ p}).Connected) : VertexOK G :=
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pre : G.Preconnected := fun a b ↦
    let ⟨p, hpa, hpb⟩ := third_vertex hn a b
    (h p ⟨a, hpa.symm⟩ ⟨b, hpb.symm⟩).map
      (SimpleGraph.Embedding.induce {w | w ≠ p}).toHom
  And.intro (SimpleGraph.Connected.mk pre) h

theorem TwoCuts.no_unique (h : TwoCuts G) (P : V → Prop)
    (hi : ∃ a, P a) (ho : ∃ b, ¬ P b)
    (uniq : ∀ ⦃a b⦄, Cross G P a b → a = x ∧ b = y) : False :=
  let ⟨_, _, _, _, h₁, h₂, ne⟩ := h P hi ho
  ne ⟨(uniq h₁).1.trans (uniq h₂).1.symm, (uniq h₁).2.trans (uniq h₂).2.symm⟩

end Isolation43

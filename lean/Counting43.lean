import Small43
import Cuts43

/-! Disjoint cliques, the distance-one test, and the three spare vertices. -/

open SimpleGraph Finset
open scoped Classical

namespace Isolation43
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
  {A B C D : Finset V} {a b x y z : V}

/-- The two cliques have no joining edge. -/
def Apart (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ ⦃u v⦄, u ∈ A → v ∈ B → ¬ G.Adj u v

/-- An external point of the two cliques. -/
def Out (A B : Finset V) (x : V) : Prop := x ∉ A ∧ x ∉ B

theorem Apart.symm (h : Apart G A B) : Apart G B A :=
  fun _ _ hv hu e ↦ h hu hv e.symm

theorem misses_clique (hA : G.IsNClique k A) (ha : a ∈ A)
    (miss : ∀ w ∈ C, ¬ Near G a w) : Disjoint A C :=
  Finset.disjoint_left.mpr fun ⦃w⦄ hw hw' ↦
    miss w hw' (if eq : w = a then Or.inl eq else Or.inr (hA.isClique ha hw (Ne.symm eq)))

theorem witness_pair (hp : Remote G k) (hA : G.IsNClique k A) (hk : 1 < k) :
    ∃ B : Finset V, G.IsNClique k B ∧ Disjoint A B :=
  let ⟨_, ha, _, hb, ne⟩ := one_lt_card.mp (hk.trans_eq hA.card_eq.symm)
  let ⟨B, hB, h⟩ := hp (hA.isClique ha hb ne)
  ⟨B, hB, misses_clique hA ha (fun w hw ↦ (h w hw).1)⟩

variable [Fintype V]

theorem three_cliques (hA : G.IsNClique k A) (hB : G.IsNClique k B)
    (hC : G.IsNClique k C) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) : 3 * k ≤ Fintype.card V :=
  have h : (A ∪ B ∪ C).card ≤ Fintype.card V := card_le_univ _
  have h₁ := card_union_of_disjoint ab
  have h₂ := card_union_of_disjoint (disjoint_union_left.mpr ⟨ac, bc⟩)
  have a' := hA.card_eq
  have b' := hB.card_eq
  have c' := hC.card_eq
  by omega

/-- Distance one: the witness for the joining edge is a completely new clique. -/
theorem remote_apart (hp : Remote G k) (hn : Fintype.card V < 3 * k)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B) : Apart G A B :=
  fun _ _ ha hb e ↦
    let ⟨_, hW, h⟩ := hp e
    have aw := misses_clique hA ha (fun w hw ↦ (h w hw).1)
    have bw := misses_clique hB hb (fun w hw ↦ (h w hw).2)
    hn.not_ge (three_cliques hA hB hW ab aw bw)

/-- If there is room for at most three extra points, three named outsiders exhaust them. -/
theorem cover_three (hn : Fintype.card V < 2 * k + 4)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B)
    (hx : Out A B x) (hy : Out A B y) (hz : Out A B z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∀ w, w ∈ A ∨ w ∈ B ∨ w = x ∨ w = y ∨ w = z :=
  have cr : ({x, y, z} : Finset V).card = 3 :=
    (card_insert_of_notMem (show x ∉ ({y, z} : Finset V) by simp [xy, xz])).trans
      (congrArg (· + 1) (card_pair yz))
  have dis : Disjoint (A ∪ B) ({x, y, z} : Finset V) := by
    simp [disjoint_insert_right, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  have cu := card_union_of_disjoint ab
  have c := card_union_of_disjoint dis
  have a' := hA.card_eq
  have b' := hB.card_eq
  have le := card_le_univ (A ∪ B ∪ {x, y, z})
  have eq := (card_eq_iff_eq_univ (A ∪ B ∪ {x, y, z})).mp (by omega)
  fun w ↦
    have hw : w ∈ A ∪ B ∪ ({x, y, z} : Finset V) := eq.symm ▸ mem_univ w
    by simpa only [mem_union, mem_insert, mem_singleton, or_assoc] using hw

/-- Pairs across the two sides still do not overlap after replacing a clique on each side. -/
theorem replacement_disjoint (hp : Remote G k) (hn : Fintype.card V < 3 * k)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (hC : G.IsNClique k C)
    (hD : G.IsNClique k D) (ab : Disjoint A B) (bc : Disjoint B C)
    (ad : Disjoint A D) : Disjoint C D :=
  have nac : ¬ Disjoint A C := fun ac ↦ hn.not_ge (three_cliques hA hB hC ab ac bc)
  let ⟨q, hqa, hqc⟩ := Finset.not_disjoint_iff.mp nac
  Finset.disjoint_left.mpr fun ⦃p⦄ hpc hpd ↦
    have ne : q ≠ p := fun eq ↦ Finset.disjoint_left.mp ad hqa (eq.symm ▸ hpd)
    remote_apart hp hn hA hD ad hqa hpd (hC.isClique hqc hpc ne)

omit [Fintype V] in
/-- When disjoint cliques have no cross edges, no clique can use both. -/
theorem one_side (ab : Disjoint A B) (sep : Apart G A B) (hC : G.IsNClique k C)
    (sub : ∀ w ∈ C, w ∈ A ∨ w ∈ B) : C ⊆ A ∨ C ⊆ B :=
  if h : Disjoint C A then
    Or.inr (fun _ hw ↦ (sub _ hw).resolve_left (Finset.disjoint_left.mp h hw))
  else
    let ⟨a, hac, haa⟩ := Finset.not_disjoint_iff.mp h
    Or.inl (fun w hw ↦ (sub w hw).resolve_right fun hwb ↦
      have ne : a ≠ w := fun eq ↦ Finset.disjoint_left.mp ab haa (eq.symm ▸ hwb)
      sep haa hwb (hC.isClique hac hw ne))

end Isolation43

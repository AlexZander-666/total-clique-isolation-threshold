import Counting43

/-! The lower bound in the common, weaker graph class. -/

open SimpleGraph Finset
open scoped Classical

namespace Isolation43
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
  {A B C D : Finset V} {a b x y z : V}

/-- In the distance-two case the only possible crossing of C ∪ {a} is ax. -/
theorem lone_crossing
    (cover : ∀ w, w ∈ C ∨ w ∈ D ∨ w = a ∨ w = b ∨ w = x)
    (cd : Apart G C D) (cb : ∀ u ∈ C, ¬ G.Adj u b)
    (ad : ∀ v ∈ D, ¬ G.Adj a v) (ab : ¬ G.Adj a b)
    (cx : ∀ u ∈ C, ¬ G.Adj u x) :
    ∀ ⦃u v⦄, Cross G (fun t ↦ t ∈ C ∨ t = a) u v → u = a ∧ v = x :=
  fun u v e ↦
    have huv := e.2.2
    have nv : v ∉ C := fun h ↦ e.2.1 (Or.inl h)
    have va : v ≠ a := fun h ↦ e.2.1 (Or.inr h)
    have cases := ((cover v).resolve_left nv)
    e.1.elim
      (fun hu ↦ False.elim (cases.elim
        (fun hv ↦ cd hu hv huv)
        (fun rest ↦ ((rest.resolve_left va).elim
          (fun eq ↦ cb u hu (eq ▸ huv))
          (fun eq ↦ cx u hu (eq ▸ huv))))))
      (fun eq ↦
        have hav : G.Adj a v := eq ▸ huv
        have nd : v ∉ D := fun hd ↦ ad v hd hav
        have nb : v ≠ b := fun eb ↦ ab (eb ▸ hav)
        ⟨eq, (((cases.resolve_left nd).resolve_left va).resolve_left nb)⟩)

variable [Fintype V]

/-- Distance two. The three outsiders are counted relative to the *new* cliques. -/
theorem no_shared_exit (hp : Remote G k) (cut : TwoCuts G)
    (hn : Fintype.card V < 3 * k) (hs : Fintype.card V < 2 * k + 4)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B) (ax : G.Adj a x) (bx : G.Adj b x) : False :=
  let ⟨C, hC, fc⟩ := hp bx
  let ⟨D, hD, fd⟩ := hp ax
  have bc := misses_clique hB hb (fun w hw ↦ (fc w hw).1)
  have ad := misses_clique hA ha (fun w hw ↦ (fd w hw).1)
  have cd := replacement_disjoint hp hn hA hB hC hD ab bc ad
  have na : a ∉ C := fun hc ↦ (fc a hc).2 (Or.inr ax.symm)
  have nb : b ∉ D := fun hd ↦ (fd b hd).2 (Or.inr bx.symm)
  have acd : Out C D a := ⟨na, Finset.disjoint_left.mp ad ha⟩
  have bcd : Out C D b := ⟨Finset.disjoint_left.mp bc hb, nb⟩
  have xcd : Out C D x :=
    ⟨fun hx ↦ (fc x hx).2 (Or.inl rfl), fun hx ↦ (fd x hx).2 (Or.inl rfl)⟩
  have ne : a ≠ b := fun eq ↦ Finset.disjoint_left.mp ab ha (eq.symm ▸ hb)
  have cover := cover_three hs hC hD cd acd bcd xcd ne ax.ne bx.ne
  have unique := lone_crossing cover (remote_apart hp hn hC hD cd)
    (fun _ hu ↦ remote_apart hp hn hC hB bc.symm hu hb)
    (fun _ hv ↦ remote_apart hp hn hA hD ad ha hv)
    (remote_apart hp hn hA hB ab ha hb)
    (fun u hu e ↦ (fc u hu).2 (Or.inr e.symm))
  cut.no_unique (fun t ↦ t ∈ C ∨ t = a) ⟨a, Or.inr rfl⟩
    ⟨b, fun h ↦ h.elim bcd.1 ne.symm⟩ unique

/-- An endpoint outside both cliques joined to the first one. -/
def Exit (G : SimpleGraph V) (A B : Finset V) (x : V) : Prop :=
  Out A B x ∧ ∃ a ∈ A, G.Adj a x

def Solo (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x, Exit G A B x ∧ ∀ y, Exit G A B y → y = x

omit [Fintype V] in
theorem has_exit (hc : G.Connected) (neA : A.Nonempty) (neB : B.Nonempty)
    (ab : Disjoint A B) (sep : Apart G A B) : ∃ x, Exit G A B x :=
  let ⟨b, hb⟩ := neB
  let ⟨a, x, ha, hx, e⟩ := exists_cross hc (· ∈ A) neA
    ⟨b, Finset.disjoint_left.mp ab.symm hb⟩
  ⟨x, ⟨hx, fun hx' ↦ sep ha hx' e⟩, a, ha, e⟩

theorem solo_or_solo (hs : Fintype.card V < 2 * k + 4)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B)
    (ex : Exit G A B x) (ey : Exit G B A y)
    (none : ∀ ⦃z⦄, Exit G A B z → Exit G B A z → False) :
    Solo G A B ∨ Solo G B A :=
  if s : Solo G A B then Or.inl s else
    have more : ∃ t, Exit G A B t ∧ t ≠ x :=
      Classical.byContradiction fun no ↦ s ⟨x, ex, fun t et ↦
        Classical.byContradiction fun ne ↦ no ⟨t, et, ne⟩⟩
    let ⟨t, et, tx⟩ := more
    have xy : x ≠ y := fun eq ↦ none (eq ▸ ex) ey
    have ty : t ≠ y := fun eq ↦ none (eq ▸ et) ey
    have yo : Out A B y := ⟨ey.1.2, ey.1.1⟩
    have cover := cover_three hs hA hB ab ex.1 et.1 yo tx.symm xy ty
    Or.inr ⟨y, ey, fun z ez ↦
      have zx : z ≠ x := fun eq ↦ none ex (eq ▸ ez)
      have zt : z ≠ t := fun eq ↦ none et (eq ▸ ez)
      ((((cover z).resolve_left ez.1.2).resolve_left ez.1.1).resolve_left zx).resolve_left zt⟩

omit [Fintype V] in
theorem solo_crossing (sep : Apart G A B) (only : ∀ w, Exit G A B w → w = x)
    (ex : Exit G A B x) (nex : ¬ Exit G B A x)
    (e : Cross G (fun w ↦ w ∈ A ∨ w = x) a b) :
    a = x ∧ Out A B b ∧ G.Adj x b :=
  have nb : b ∉ A := fun h ↦ e.2.1 (Or.inl h)
  have bx : b ≠ x := fun h ↦ e.2.1 (Or.inr h)
  have ax : a = x := e.1.resolve_left fun ha ↦
    bx (only b ⟨⟨nb, fun hb ↦ sep ha hb e.2.2⟩, a, ha, e.2.2⟩)
  have xb : G.Adj x b := ax ▸ e.2.2
  ⟨ax, ⟨nb, fun hb ↦ nex ⟨⟨ex.1.2, ex.1.1⟩, b, hb, xb.symm⟩⟩, xb⟩

omit [Fintype V] in
theorem misses_smaller (hw : G.IsNClique k C) (hA : G.IsNClique k A)
    (ha : a ∈ A) (na : a ∉ C) : ¬ C ⊆ A :=
  fun sub ↦
    have eq := eq_of_subset_of_card_le sub (hA.card_eq.trans hw.card_eq.symm).le
    na (eq.symm ▸ ha)

omit [Fintype V] in
/-- The middle edge sees every spare point and at least one point per clique. -/
theorem no_middle (hp : Remote G k) (sep : Apart G A B)
    (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B)
    (ex : Exit G A B x) (ey : Exit G B A y)
    (ne : y ≠ x) (all : ∀ w, Out A B w → Near G x w) : False :=
  let ⟨a, ha, ax⟩ := ex.2
  let ⟨b, hb, by'⟩ := ey.2
  have ynear := all y ⟨ey.1.2, ey.1.1⟩
  have xy : G.Adj x y := ynear.resolve_left ne
  let ⟨W, hw, far⟩ := hp xy
  have sub : ∀ w ∈ W, w ∈ A ∨ w ∈ B := fun w h ↦
    Classical.byContradiction fun n ↦ (far w h).1 (all w
      ⟨fun ha' ↦ n (Or.inl ha'), fun hb' ↦ n (Or.inr hb')⟩)
  (one_side ab sep hw sub).elim
    (misses_smaller hw hA ha (fun h ↦ (far a h).1 (Or.inr ax.symm)))
    (misses_smaller hw hB hb (fun h ↦ (far b h).2 (Or.inr by'.symm)))

/-- Distance at least three. The cut around the singleton exit forces a middle edge. -/
theorem no_solo (hp : Remote G k) (cut : TwoCuts G)
    (hs : Fintype.card V < 2 * k + 4) (hA : G.IsNClique k A)
    (hB : G.IsNClique k B) (ab : Disjoint A B) (sep : Apart G A B)
    (none : ∀ ⦃z⦄, Exit G A B z → Exit G B A z → False)
    (ey : Exit G B A y) (solo : Solo G A B) : False :=
  let ⟨x, ex, only⟩ := solo
  have ne : y ≠ x := fun eq ↦ none ex (eq ▸ ey)
  let ⟨_, v, _, w, e, f, diff⟩ := cut (fun t ↦ t ∈ A ∨ t = x)
    ⟨x, Or.inr rfl⟩ ⟨y, fun h ↦ h.elim ey.1.2 ne⟩
  let ⟨hu, ov, xv⟩ := solo_crossing sep only ex (none ex) e
  let ⟨ht, ow, xw⟩ := solo_crossing sep only ex (none ex) f
  have vw : v ≠ w := fun eq ↦ diff ⟨hu.trans ht.symm, eq⟩
  have cover := cover_three hs hA hB ab ex.1 ov ow xv.ne xw.ne vw
  have all : ∀ p, Out A B p → Near G x p := fun p op ↦
    (((cover p).resolve_left op.1).resolve_left op.2).elim Or.inl
      (fun h ↦ Or.inr (h.elim (fun eq ↦ eq.symm ▸ xv) (fun eq ↦ eq.symm ▸ xw)))
  no_middle hp sep hA hB ab ex ey ne all

theorem pair_lower (hc : G.Connected) (hp : Remote G k) (cut : TwoCuts G)
    (hk : 0 < k) (hA : G.IsNClique k A) (hB : G.IsNClique k B) (ab : Disjoint A B) :
    bound k ≤ Fintype.card V :=
  Nat.le_of_not_gt fun lt ↦
    have hn := lt_of_lt_of_le lt (min_le_left _ _)
    have hs := lt_of_lt_of_le lt (min_le_right _ _)
    have sep := remote_apart hp hn hA hB ab
    have neA := card_pos.mp (hk.trans_eq hA.card_eq.symm)
    have neB := card_pos.mp (hk.trans_eq hB.card_eq.symm)
    let ⟨_, ex⟩ := has_exit hc neA neB ab sep
    let ⟨_, ey⟩ := has_exit hc neB neA ab.symm sep.symm
    have none : ∀ ⦃z⦄, Exit G A B z → Exit G B A z → False := fun _ left right ↦
      let ⟨_, ha, ax⟩ := left.2
      let ⟨_, hb, bx⟩ := right.2
      no_shared_exit hp cut hn hs hA hB ab ha hb ax bx
    (solo_or_solo hs hA hB ab ex ey none).elim
      (no_solo hp cut hs hA hB ab sep none ey)
      (no_solo hp cut hs hB hA ab.symm sep.symm (fun _ p q ↦ none q p) ex)

/-- All smaller orders are excluded for the edge-deletion class. -/
theorem edge_lower (hk : 3 ≤ k) (hn : k + 2 < Fintype.card V)
    (h : EdgeOK G) (ht : 3 ≤ iota G k) : bound k ≤ Fintype.card V :=
  have hp := remote_of_three ht
  let ⟨_, hA⟩ := hp.has_clique h.1 (by omega)
  let ⟨_, hB, ab⟩ := witness_pair hp hA (by omega)
  pair_lower h.1 hp h.twoCuts (by omega) hA hB ab

/-- All smaller orders are also excluded for the vertex-deletion class. -/
theorem vertex_lower (hk : 3 ≤ k) (hn : k + 2 < Fintype.card V)
    (h : VertexOK G) (ht : 3 ≤ iota G k) : bound k ≤ Fintype.card V :=
  edge_lower hk hn (h.edgeOK (by omega)) ht

end Isolation43

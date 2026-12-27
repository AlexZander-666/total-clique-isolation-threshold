import Defs43

/-! The original definition, including its empty and two-vertex cases. -/

open SimpleGraph Finset
open scoped Classical

namespace Isolation43
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} {D W : Finset V}

theorem iota_le (h : Total G k D) : iota G k ≤ D.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ S : Finset V, Total G k S ∧ S.card = n}) ⟨D, h, rfl⟩

theorem iota_attained [Fintype V] (hc : G.Connected) (hk : 0 < k)
    (hn : 1 < Fintype.card V) : ∃ D : Finset V, Total G k D ∧ D.card = iota G k :=
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have all : Total G k univ :=
    ⟨fun x _ ↦
      let ⟨y, hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
      ⟨y, mem_univ _, hxy⟩,
     fun _ hw ↦
      let ⟨w, hw'⟩ := card_pos.mp (hk.trans_eq hw.card_eq.symm)
      ⟨w, mem_univ _, w, hw', Or.inl rfl⟩⟩
  Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset V, Total G k S ∧ S.card = n})
    ⟨_, univ, all, rfl⟩

theorem empty_iff : Total G k ∅ ↔ ¬ ∃ W : Finset V, G.IsNClique k W := by
  simp [Total]

theorem singleton_fails (x : V) : ¬ Total G k {x} :=
  fun h ↦
    let ⟨_, hy, hxy⟩ := h.1 x (mem_singleton_self _)
    hxy.ne (mem_singleton.mp hy).symm

theorem pair_no_isolates (h : G.Adj u v) :
    ∀ x ∈ ({u, v} : Finset V), ∃ y ∈ ({u, v} : Finset V), G.Adj x y :=
  fun _ hx ↦ (mem_insert.mp hx).elim
    (fun e ↦ ⟨v, mem_insert_of_mem (mem_singleton_self _), e.symm ▸ h⟩)
    (fun hv ↦ ⟨u, mem_insert_self _ _, (mem_singleton.mp hv).symm ▸ h.symm⟩)

/-- If no pair can isolate, every edge leaves a clique. -/
theorem remote_of_three (ht : 3 ≤ iota G k) : Remote G k :=
  fun u v h ↦ Classical.byContradiction fun no ↦
    have total : Total G k {u, v} :=
      ⟨pair_no_isolates h, fun W hw ↦ Classical.byContradiction fun miss ↦
        no ⟨W, hw, fun w hwm ↦
          ⟨fun hu ↦ miss ⟨u, mem_insert_self _ _, w, hwm, hu⟩,
           fun hv ↦ miss ⟨v, mem_insert_of_mem (mem_singleton_self _), w, hwm, hv⟩⟩⟩⟩
    (show ¬ 3 ≤ (2 : ℕ) by decide) (ht.trans ((iota_le total).trans card_le_two))

/-- A small nonempty set without isolated vertices must be an adjacent pair. -/
theorem small_pair (h : Total G k D) (hne : D.Nonempty) (hd : D.card ≤ 2) :
    ∃ x y, G.Adj x y ∧ D = {x, y} :=
  let ⟨x, hx⟩ := hne
  let ⟨y, hy, hxy⟩ := h.1 x hx
  have sub : ({x, y} : Finset V) ⊆ D :=
    fun _ hm ↦ (mem_insert.mp hm).elim
      (fun e ↦ e.symm ▸ hx) (fun e ↦ (mem_singleton.mp e).symm ▸ hy)
  ⟨x, y, hxy, (eq_of_subset_of_card_le sub (hd.trans_eq (card_pair hxy.ne).symm)).symm⟩

theorem remote_no_pair (hp : Remote G k) (h : G.Adj u v) : ¬ Total G k {u, v} :=
  fun tot ↦
    let ⟨W, hw, far⟩ := hp h
    let ⟨_, hd, w, hw', hn⟩ := tot.2 W hw
    (mem_insert.mp hd).elim
      (fun e ↦ (far w hw').1 (show Near G u w from e ▸ hn))
      (fun e ↦ (far w hw').2 (show Near G v w from (mem_singleton.mp e) ▸ hn))

theorem Remote.has_clique [Fintype V] (hp : Remote G k) (hc : G.Connected)
    (hn : 1 < Fintype.card V) : ∃ A : Finset V, G.IsNClique k A :=
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let ⟨u⟩ := hc.nonempty
  let ⟨_, huv⟩ := hc.preconnected.exists_adj_of_nontrivial u
  let ⟨A, hA, _⟩ := hp huv
  ⟨A, hA⟩

/-- The edge test is exact on the domain, not restricted to graphs already containing a clique. -/
theorem edge_criterion [Fintype V] (hc : G.Connected) (hk : 0 < k)
    (hn : 1 < Fintype.card V) : 3 ≤ iota G k ↔ Remote G k :=
  ⟨remote_of_three, fun hp ↦
    let ⟨D, tot, he⟩ := iota_attained hc hk hn
    have hne : D.Nonempty :=
      Classical.byContradiction fun no ↦
        empty_iff.mp (not_nonempty_iff_eq_empty.mp no ▸ tot) (hp.has_clique hc hn)
    Nat.le_of_not_gt fun hlt ↦
      let ⟨_, _, ha, eq⟩ := small_pair tot hne (show D.card ≤ 2 by omega)
      remote_no_pair hp ha (eq ▸ tot)⟩

end Isolation43

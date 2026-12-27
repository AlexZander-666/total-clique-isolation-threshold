import Isolation43

/-!
# Independent encoding of the statement using induced graphs

Translate the two parts of feasibility literally as "no isolated vertices in G[D]"
and "no k-clique in G minus the closed neighbourhood of D". These use Mathlib's
IsIsolated and CliqueFree predicates. No assumption is made that D is nonempty.
-/

open SimpleGraph Finset
namespace Isolation43.Literal

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Finset V}

/-- Closed neighbourhood, written directly as membership or adjacency. -/
def closed (G : SimpleGraph V) (D : Finset V) : Set V :=
  {v | v ∈ D ∨ ∃ d ∈ D, G.Adj d v}

/-- The definition with both induced subgraphs. -/
def admissible (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  (∀ x, ¬ (G.induce (D : Set V)).IsIsolated x) ∧ (G.induce (closed G D)ᶜ).CliqueFree k

noncomputable def number (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, admissible G k D ∧ D.card = n}

theorem in_closed {w : V} : w ∈ closed G D ↔ ∃ d ∈ D, Near G d w :=
  ⟨fun h ↦ h.elim (fun hw ↦ ⟨w, hw, Or.inl rfl⟩)
    (fun ⟨d, hd, e⟩ ↦ ⟨d, hd, Or.inr e⟩),
   fun ⟨d, hd, h⟩ ↦ h.elim (fun e ↦ Or.inl (e.symm ▸ hd))
    (fun adj ↦ Or.inr ⟨d, hd, adj⟩)⟩

theorem no_isolates :
    (∀ x, ¬ (G.induce (D : Set V)).IsIsolated x) ↔
    ∀ x ∈ D, ∃ y ∈ D, G.Adj x y :=
  ⟨fun h x hx ↦ Classical.byContradiction fun no ↦
    h ⟨x, hx⟩ (fun y hy ↦ no ⟨y.val, y.property, induce_adj.mp hy⟩),
   fun h x isolated ↦
    let ⟨y, hy, e⟩ := h x.val x.property
    isolated ⟨y, hy⟩ (induce_adj.mpr e)⟩

theorem residual :
    (G.induce (closed G D)ᶜ).CliqueFree k ↔
    ∀ W : Finset V, G.IsNClique k W → ∃ d ∈ D, ∃ w ∈ W, Near G d w :=
  (G.cliqueFree_induce_iff _ _).trans
    ⟨fun h W hw ↦ Classical.byContradiction fun miss ↦
      have sub : (W : Set V) ⊆ (closed G D)ᶜ := fun w hwm hcl ↦
        let ⟨d, hd, e⟩ := in_closed.mp hcl
        miss ⟨d, hd, w, hwm, e⟩
      h sub hw,
     fun h _ sub hw ↦
      let ⟨d, hd, _, hwm, e⟩ := h _ hw
      sub hwm (in_closed.mpr ⟨d, hd, e⟩)⟩

theorem admissible_iff : admissible G k D ↔ Total G k D :=
  and_congr no_isolates residual

theorem number_eq (G : SimpleGraph V) (k : ℕ) : number G k = iota G k := by
  simp only [number, iota, admissible_iff]

theorem min_exists [Fintype V] (hc : G.Connected) (hk : 3 ≤ k)
    (hn : k + 2 < Fintype.card V) :
    IsLeast {n : ℕ | ∃ D : Finset V, admissible G k D ∧ D.card = n} (number G k) :=
  let ⟨D, hd, he⟩ := iota_attained (k := k) hc (by omega) (by omega)
  ⟨⟨D, admissible_iff.mpr hd, he.trans (number_eq G k).symm⟩,
   fun _ ⟨_, hf, eq⟩ ↦ (number_eq G k).le.trans ((iota_le (admissible_iff.mp hf)).trans_eq eq)⟩

/-- Both least orders, with the deletion tests and order restriction in the statement. -/
theorem pair (k : ℕ) (hk : 3 ≤ k) :
    IsLeast {n : ℕ | k + 2 < n ∧ ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U),
      Fintype.card U = n ∧
        (G.Connected ∧ ∀ p : U, (G.induce {v | v ≠ p}).Connected) ∧
        3 ≤ number G k} (min (3*k) (2*k+4)) ∧
    IsLeast {n : ℕ | k + 2 < n ∧ ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U),
      Fintype.card U = n ∧
        (G.Connected ∧ ∀ ⦃u v⦄, G.Adj u v → (G.deleteEdges {s(u, v)}).Connected) ∧
        3 ≤ number G k} (min (3*k) (2*k+4)) := by
  simpa only [number_eq, Orders, VertexOK, EdgeOK] using first_orders k hk

end Isolation43.Literal

import Critical.CollarIMS

/-! Complete the transition to a smooth square partition, and
localize the defect of the plateau test to its enlarged support. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {χ θ τ : Cut} {D : ℝ}

def SymmetricCut (χ : Cut) : Prop :=
  ∀ u v : UnitTorusDomain,
    ⟪(u:UnitTorusL2),(χ v:UnitTorusL2)⟫_ℂ = ⟪(χ u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ

theorem Regular.multiplier (h : Regular A χ t D) (g : Regular A θ t D)
    (hc : 0 ≤ D) (hχ : SymmetricCut χ) (hθ : SymmetricCut θ)
    (he : ∀ u, χ (χ u) + θ (θ u) = u) (hp : Positive (boost A t)) :
    EnergyCut (boost A t) χ (Real.sqrt (1+2*D)) := by
  intro u
  refine hp.cut (w := θ u) (by positivity : 0 ≤ 2*D) ?_
  have hi : ‖(χ u:UnitTorusL2)‖^2 + ‖(θ u:UnitTorusL2)‖^2 = ‖(u:UnitTorusL2)‖^2 := by
    have hh := congrArg (fun v : UnitTorusDomain => (⟪(u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re) (he u)
    simp only [Submodule.coe_add,inner_add_right,hχ u,hθ u,Complex.add_re] at hh
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hh
  have hh := congrArg (fun v : UnitTorusDomain => (⟪A u,(v:UnitTorusL2)⟫_ℂ).re) (he u)
  simp only [Submodule.coe_add,inner_add_right,Complex.add_re] at hh
  have hl := h u
  have hr := g u
  unfold defect at hl hr
  simp only [boost_diag,energy]
  linarith only [hi,congrArg (t * ·) hh,hl,hr]

theorem Regular.restrict (h : Regular A θ t D) (hd : 0 ≤ D)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (ht : ∀ u, θ (τ u) = θ u)
    (hp : ∀ u v, ⟪(τ u:UnitTorusL2),A (θ v)⟫_ℂ = ⟪(u:UnitTorusL2),A (θ v)⟫_ℂ)
    (hn : ∀ u, ‖(τ u:UnitTorusL2)‖ ≤ ‖P u‖)
    (u : UnitTorusDomain) : t*defect A θ u ≤ D*‖P u‖^2 := by
  have hh := (h (τ u)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hn u) 2) hd)
  unfold defect at hh ⊢
  rwa [ht,hs (τ u),hp,← hs u] at hh

def Regular.zone (h : Regular A θ t D) (hd : 0 ≤ D)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (ht : ∀ u, θ (τ u) = θ u)
    (hp : ∀ u v, ⟪(τ u:UnitTorusL2),A (θ v)⟫_ℂ = ⟪(u:UnitTorusL2),A (θ v)⟫_ℂ)
    (hn : ∀ u, ‖(τ u:UnitTorusL2)‖ ≤ ‖P u‖) (hP : ‖P‖ ≤ 1)
    (hb : ∀ u, ‖(θ u:UnitTorusL2)‖ ≤ ‖P u‖) :
    Zone A P t (D+3) where
  cut := θ
  bound := hb
  twice u :=
    ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans
      ((hb _).trans (((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans
        (hb _)))
  ims u := by
    have he := h.restrict hd hs ht hp hn u
    unfold defect at he
    unfold energy
    linarith only [he,pow_le_pow_left₀ (norm_nonneg _) (hb u) 2]

end Critical.Collar

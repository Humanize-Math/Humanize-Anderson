import Critical.AverageProjected
import Critical.AverageApprox

/-! Local resolvent averaging in the positive scalar damping branch
of §5. The hypotheses on the anchor are deterministic. The constants
do not involve the ambient number of low eigenvalues. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem local_average (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {σ g h : ℝ}, 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 →
      ∀ (b : Sample Ω) (ω : Ω) (a : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (C*n*w) →
        Screen.Lower a (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (ref b ω a (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖test b ω P g (w^2) σ x‖) ≤
          budget δ⁻¹ h n g (n^24) := by
  filter_upwards [approximation C δ κ hd hk,eventually_gt_atTop (1:ℝ)] with n hr hn
  intro w hl hu σ g h hs hc hg hg₁ hh hh₁ he b ω a P z hp hgap herr
  have hw := (Real.exp_pos _).trans_le hl
  have ht := sq_pos_of_pos hw
  obtain ⟨U,hi,_,hU⟩ := reference b ω a ht hd hgap
  have h₀ (u : UnitTorusDomain) :
      δ/w^2*‖(u:UnitTorusL2)‖^2 ≤ (⟪ref b ω a (w^2) u,(u:UnitTorusL2)⟫_ℂ).re := by
    change _ ≤ (⟪b.A ω u + Screen.corr a (w^2) u,(u:UnitTorusL2)⟫_ℂ).re
    rw [inner_add_left,Complex.add_re]
    exact hgap u
  obtain ⟨S,hS,hsize,K,hrange,hK⟩ := hr w hl hu hs hc hp hi h₀ herr hU a
  refine (projected b ω P a S hp.norm ht hg hg₁ hs hn hc hh hh₁
    (inv_nonneg.mpr hd.le) he hi hU hK hrange).trans ?_
  have hn' := zero_lt_one.trans hn
  unfold budget
  gcongr

end Critical.LocalAverage

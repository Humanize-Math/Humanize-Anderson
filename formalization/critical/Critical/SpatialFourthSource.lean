import Critical.SpatialFourthExponent

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthSourceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {f : UnitTorusL2} {c : ℝ}

/-- The correction can be taken from a different reference matrix. -/
theorem screened_top (hB : 0 ≤ B) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {S : Sample Z}
        {y : Z} {u f : UnitTorusL2} (hu : u ∈ UnitTorusDomain),
        S.A y ⟨u,hu⟩ + Screen.corr (matrixHeat G hG) (w^2) u = f →
        (∀ x, W x w ξ u ≤ w^2*B) → (∀ᵐ x ∂ν, ‖f x‖ ≤ B/w^2) →
          Top S y u w ξ A := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := corr_scalar
  let ξ := (γ/2)/(2*Real.pi)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hk : 2*Real.pi*ξ ≤ γ/2 := by unfold ξ; rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨ξ, max B (B+D*Real.exp ξ*B), hξ, hB.trans (le_max_left _ _), ?_⟩
  intro w hs G hG S y u f hu eq hm hf
  have hw := hs.pos
  refine ⟨hu,fun x => (hm x).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)),?_⟩
  rw [eq_sub_of_add_eq eq]
  filter_upwards [Lp.coeFn_sub f (Screen.corr (matrixHeat G hG) (w^2) u),
    hc hw hs.unit hs.pi hξ hk hG u,hf] with x hx h₁ h₂
  rw [hx,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add h₂
    (h₁.trans (mul_le_mul_of_nonneg_left (hm x) (by positivity)))).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg w))
  exact le_of_eq (by field_simp; ring)

theorem corr_size (a : RealAxis.HeatSymbol) (ht : 0 < t) :
    ‖Screen.corr a t‖ ≤ t⁻¹ := by
  have hh (s : ℝ) : ‖a.L s‖ ≤ (RealAxis.HeatSymbol.time s)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
    Real.sq_sqrt ht.le] using hh (-Real.log (Real.sqrt t))

theorem screened_size (α : RealAxis.HeatSymbol) (hw : 0 < w)
    {v : UnitTorusL2} (eq : v + Screen.corr α (w^2) u = f)
    (hu : ‖u‖ ≤ L) (hf : w^2*‖f‖ ≤ L) : w^2*‖v‖ ≤ 2*L := by
  rw [eq_sub_of_add_eq eq]
  have hw' := sq_pos_of_pos hw
  have he := (Screen.corr α (w^2)).le_of_opNorm_le (corr_size α hw') u
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw'.le).trans ?_
  rw [mul_add,two_mul]
  refine add_le_add hf ((mul_le_mul_of_nonneg_left he hw'.le).trans ?_)
  rwa [← mul_assoc,mul_inv_cancel₀ hw'.ne',one_mul]

end Critical.Shield.Spatial

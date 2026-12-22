import PaperAlignment.CommonRecenterKernelMean

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterShortUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonRecenterShortProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}





theorem reference_short (P : ProbabilityMeasure Ω) (hβ : 0 < β) :
    ∃ B γ L : ℝ, 0 < γ ∧ 0 ≤ L ∧ ∀ {y : Contact (Space Ω) β} {t ε : ℝ},
      PreparedEntry y t → Shield.Spatial.Small (Real.exp t) →
      ∀ p v : Reference y, 0 ≤ ε → (∀ i j, |p.G i j - v.G i j| ≤ ε) →
      Bounded p.changed zero_lt_one le_rfl B ∧ Bounded v.changed zero_lt_one le_rfl B ∧
      ∀ q : Pair, ‖sampleMean P p.changed zero_lt_one le_rfl q -
        sampleMean P v.changed zero_lt_one le_rfl q‖ ≤
        (L*Real.sqrt ε)*Real.exp (-γ*(dist q.1 q.2/Real.exp t)) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := changed_decay (Ω := Ω) hβ zero_lt_one le_rfl
  let T := 512*(heatConstant 1/β)^2
  have hT : 0 ≤ T := by unfold T; positivity
  let L := Real.sqrt (T*(2*C))
  refine ⟨C,γ/2,L,half_pos hγ,Real.sqrt_nonneg _,?_⟩
  intro y t ε hy hs p v he hd
  obtain ⟨G,hG,ha,ht,hv⟩ := hy
  have hr := Real.exp_pos t
  have hr' : Real.exp t^2 ≤ 1 := pow_le_one₀ hr.le hs.unit
  have hh (u : Reference y) (w : Space Ω) (q : Pair) :=
    h hr hs.unit hs.pi hG y w u ha ht (hv w) q
  have hb (u : Reference y) : Bounded u.changed zero_lt_one le_rfl C := by
    intro w q
    exact (hh u w q).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (div_nonneg dist_nonneg hr.le))))
  refine ⟨hb p,hb v,fun q => ?_⟩
  ·
    refine difference_mean (y := p.changed) (z := v.changed) P zero_lt_one le_rfl q ?_
    intro w
    exact interpolate_norm he hT hC
      (p.entry_near v zero_lt_one le_rfl (ht.trans_le hr') he hd w q)
      (hh p w q) (hh v w q)

end Comparison
end Critical.Shield.Reset

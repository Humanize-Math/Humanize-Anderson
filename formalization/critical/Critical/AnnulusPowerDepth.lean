import Critical.SpatialRestartFourthShell
import Critical.SpatialFourthCourse
import Critical.AnnulusPowerRecourse

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}



theorem full_cost16 (h : Channel a W₀ j w M hG) (b : Bare a z K)
    (u : UnitTorusDomain) (s κ : ℝ) :
    cost16 s κ ((matrixHeat G hG).D u) ≤
      cost16 s κ ((a.pre j).A z u) + (feeFactor q*q.setup.M+K)*cost16 s κ u/a.τ := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hM := q.setup.nonneg
  have hc := cost16_nn s κ u
  have he : cost16 s κ ((a.pre j).A z u - (a.pre 0).A z u) ≤
      feeFactor q*(q.setup.M*cost16 s κ u)/a.τ := by
    refine cost16_interval a.r (fun l => (a.pre l).A z u) h.bound (Nat.zero_le _)
      ht (by positivity) (fun l _ hl => a.r.first _ (hl.trans_le h.bound)) ?_
    intro l _ _
    rw [single h.base h.plan]
    exact (cost16_far (a.r.pos _) h.plan.pos hM _ ((sheet W₀ a (ticks a) l).range z) _).trans_eq
      (by ring)
  have hs : cost16 s κ ((a.pre 0).V z u) ≤ K/a.τ*cost16 s κ u := by
    rw [cost16,cost16,←sixteen_scale (W_cts _ _ _) (by positivity : 0 ≤ K / a.τ)]
    exact sixteen_mono (continuous_const.mul (W_cts _ _ _)) (fun _ => W_nn _ _ _ _)
      (fun x => b.weight_seed x _ _ _)
  have hf : (matrixHeat G hG).D u = (a.pre 0).A z u - (a.pre 0).V z u := by
    rw [Sample.apply,h.base,h.symbol,add_sub_cancel_right]
  have h₁ := cost16_sub s κ ((a.pre j).A z u) ((a.pre j).A z u - (a.pre 0).A z u)
  rw [sub_sub_cancel] at h₁
  rw [hf]
  exact (cost16_sub _ _ _ _).trans ((add_le_add (h₁.trans (add_le_add le_rfl he)) hs).trans_eq
    (by ring))

end Critical.Shield.Spatial.Quartic

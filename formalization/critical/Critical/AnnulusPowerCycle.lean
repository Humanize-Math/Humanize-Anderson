import Critical.AnnulusPowerCarry

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highCycleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {Y : ℝ}

def amplitude16 (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (t Y : ℝ) (i : ℕ) :=
  carried16 o Y (surface16 (reads hG v t i))
    (cost16 (width t i) o.ξ ((matrixHeat G hG).D v))

theorem amplitude16_nn (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (i : ℕ) (hY : 0 ≤ Y) : 0 ≤ amplitude16 o hG v t Y i :=
  hY.trans (carried16_base o hY (surface16_nn _) (cost16_nn _ _ _)).1

def turnover16 (o : Optic Z β) (T C : ℝ) := (1+6*o.C) * flux16 o T C

theorem turnover16_nn (o : Optic Z β) (hT : 0 ≤ T) (C : ℝ) :
    0 ≤ turnover16 o T C := by
  have hc := o.hc
  exact mul_nonneg (by positivity) (flux16_nn o hT C)

theorem cycle16_bound (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hY : 0 ≤ Y) (hY' : Real.exp t^4 ≤ Y^16)
    (hs : width t i^2 ≤ 64*a.τ) (l : ℕ) :
    cost16 (width t (i+l+1)) o.ξ ((matrixHeat G hG).D v) ≤
      flux16 o (feeFactor q*q.setup.M+K) C * fade16 l *
        amplitude16 o hG v t Y (i+l) := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hK := feeFactor_pos q
  have hM := q.setup.nonneg
  have hw := h.small.shrink (width_pos t (i+l)) (width_le t (i+l))
  refine flux16_transfer o ht (by positivity) hY (surface16_nn _) (cost16_nn _ _ _)
    ((cost16_increasing (width_pos t (i+l+1)) (width16_decrease (Nat.le_succ _))
      o.hi.le _).trans (full_cost16 h b v (width t (i+l)) o.ξ))
    (ripple16_bound o hw hv hY hY') (local16 o hG v hw) (width16_local t i l hs)

theorem cycle16 (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hY : 0 ≤ Y) (hY' : Real.exp t^4 ≤ Y^16)
    (hs : width t i^2 ≤ 64*a.τ) (l : ℕ) :
    amplitude16 o hG v t Y (i+l+1) ≤
      (1+turnover16 o (feeFactor q*q.setup.M+K) C * fade16 l) *
        amplitude16 o hG v t Y (i+l) := by
  have hw := h.small.shrink (width_pos t (i+l)) (width_le t (i+l))
  have hc := o.hc
  have h₁ := surface16_next o v hG hw
  have h₂ := mul_le_mul_of_nonneg_left (cycle16_bound o h v b hv hY hY' hs l)
    (show 0 ≤ 1+6*o.C by positivity)
  have h₃ := cost16_nn (width t (i+l)) o.ξ ((matrixHeat G hG).D v)
  unfold turnover16
  unfold amplitude16 carried16 at h₂ ⊢
  linarith only [h₁,h₂,h₃]

end Critical.Shield.Spatial.Quartic

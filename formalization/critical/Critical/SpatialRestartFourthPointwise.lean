import Critical.SpatialRestartFourthExpense

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticPointwiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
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


theorem price_discount (o : Optic Z β) (q : Plan β)
    {r v : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) (hd' : d ≤ 1) (ξ : ℝ)
    (h : r ≤ 3*Real.exp o.ξ * (gain o ξ*B+2/β*v)) :
    cellFee o q * d * r ≤ priceFactor o q ξ * d * B + expenseR o q * v := by
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg (cellFee_nn o q) hd)
  have hc := mul_le_of_le_one_left (mul_nonneg (expenseR_nn o q) hv) hd'
  unfold priceFactor transfer expenseR at *
  linarith only [he,hc]

theorem pointwise (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (hi : 1 ≤ i)
    (hl : a.τ ≤ stage t (i+1)) (hd : 0 < d) (hd' : d ≤ 1) (ξ : ℝ)
    (x : UnitTorus) :
    ‖readHeat hG v t (i+1) x - readHeat hG v t i x‖ ≤
      payment o a W₀ j t d ξ z i x * bare o hG v t i x + drift o a j t z v i x := by
  have hs := step_small h i
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have ht : a.τ ≤ stepRadius t i ^ 2 := by
    change a.τ ≤ quarterTime t i at hl
    rw [step_sq]
    linarith only [hl,quarter_pos t i]
  obtain ⟨h₁,h₂,h₃⟩ := multi h o hs hd hd' z x
  have hw := raw_slot h hs ht (step_top t i) (quarter_pos t i) (step_sq t i) h₁ h₂ h₃ v
  have hb := bare_solve (z:=z) o h v hi (hl.trans (stage_mono t (Nat.le_succ i))) x ξ
  have hm := (scale_shift hs hr (spread t i).1 (spread t i).2.1 o.hi o.he o.slow x v).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have hg := price_discount o q (W_nn x (width t i) o.ξ (behind a j (width t i) z v))
    h₁.le h₂ ξ hm
  rw [read_next hG v t i]
  unfold drift
  rw [←add_assoc]
  exact hw.trans (add_le_add hg le_rfl)

theorem majorized (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (hi : 1 ≤ i)
    (hl : a.τ ≤ stage t (i+1)) (hd : 0 < d) (hd' : d ≤ 1) (ξ : ℝ)
    (x : UnitTorus) :
    ‖diff (reads hG v t) i x‖ ≤
      payment o a W₀ j t d ξ z i x * bare o hG v t i x + extra o a j t z v i x := by
  have he := extra_move o h z v i x x
  rw [show window (slope o t i) x x = 1 by simp [window],one_mul] at he
  rw [diff,ContinuousMap.sub_apply]
  exact (pointwise o h z v i hi hl hd hd' ξ x).trans (add_le_add le_rfl he)

end Critical.Shield.Spatial.Quartic

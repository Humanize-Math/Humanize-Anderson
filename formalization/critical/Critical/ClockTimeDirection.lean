import Critical.ClockWickDue
import Critical.ClockQuarticDue
import Critical.ClockProfileEven


/-! The projected one-slot transport bound controls every entry of a kinetic measurement. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance kineticProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}





theorem measured_direction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Visit (law P : Measure (Space Ω)) scope}
      {r : b.Retained} {j : ℕ} {t : ℝ},
      b.p.Origin W φ L B → MovingProbes m → j ≤ r.k →
      t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) → t ≤ 0 →
      ∀ i l, |diff (fun k => M r j k t) i l| ≤ C * Force.Mean.price μ₀ (r.field j t) t := by
  obtain ⟨C,hC,hc⟩ := direction_test
  obtain ⟨A,hA,ha⟩ := Force.Mean.initial_transport
  refine ⟨C*A,by positivity,?_⟩
  intro b r j t ho hm hj ht h₀ i l
  obtain ⟨_,hb⟩ := ho.born
  obtain ⟨hl,hu⟩ := r.smooth_times hj ht
  obtain ⟨T,hm',he,hh⟩ := hb.smooth_tape hm ((hj.trans r.prior).trans_lt b.inside)
    hl hu (r.experiment ho hj ht)
  have hs := Force.tape_stationary W φ b.p.i m b.p.r j T hm' he hh
  have hi := r.inputs ho hj ht
  have hlim := Force.Mean.PairPath.input_limited hi 1
  have hv : Force.Mean.Valid μ₀ (r.field j t) t :=
    ⟨hlim,Force.Mean.even (hs t) (real_field ho hj ht) hi.symm,hs t⟩
  have hd : |M r j 0 t - M r j (direction i l) t| ≤ C * Force.Mean.price μ₀ (r.field j t) 0 :=
    hc hlim (hs 0) hi.symm i l
  simp only [TwoLoop.Physical.diff,even_mode ho hj ht,add_self_div_two,abs_div,
    abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  rw [mul_assoc]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans
    (hd.trans (mul_le_mul_of_nonneg_left (ha h₀ hv) hC))

end Critical.Shield.Method

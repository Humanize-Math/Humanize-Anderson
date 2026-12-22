import Critical.TangentFlowPulseStep

/-! Advancing the shorter fixed observation heat time past a genuine insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


theorem narrow_jump (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i+1 < a.r.k) (hs : priorSafe a P (i+1)) (hn : 1 ≤ a.i.length)
    (hw : HalfSpan u (a.r.logPoint (i+1)))
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hV : narrow a P u i (a.r.logPoint (i+1)) A)
    (hU : LowerSlot (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1)))
      a.i.length K (1/32) 8)
    (hT : ∀ p, Arc.Entries (supply P) p (peeling u)
      (Real.exp u) (courseField a (i+1) (a.r.logPoint (i+1))) D) :
    narrow a P u (i+1) (a.r.logPoint (i+1)) (4*(A+2^16*K)+D) := by
  have h₀ := (ho.control_stationary hmv hi.le (a.r.arc_left (i+1))).1.meas
  have h₁ := (ho.control_stationary hmv (Nat.le_of_succ_le hi.le) (a.r.arc_right i)).1.meas
  obtain ⟨hl,ht⟩ := hw.pair
  refine Arc.Rates.insert hV (Real.exp_pos _) hl ht hn hA hK hD (fun f =>
    (h₀ f).sub (h₁ f)) h₀ ?_ (hU (peeling u) ?_ ?_) hT
  · intro z f
    have hr {u : ℕ} (hj : u < a.r.k) (hs' : priorSafe a P u) (hx : a.r.logPoint (i+1) ∈ a.r.arc u) :
        unitTorusL2Conjugation (courseField a u (a.r.logPoint (i+1)) z f) =
          courseField a u (a.r.logPoint (i+1)) z (unitTorusL2Conjugation f) := by
      rw [on_field ho.origin hj hs' hx]
      exact Scan.field_real (full (visit hj hs')) ho.origin (le_refl u) (on_track hj hs' hx) z f
    simp only [ContinuousLinearMap.sub_apply,map_sub,hr hi hs (a.r.arc_left _),
      hr (Nat.lt_of_succ_lt hi) (fun u hu => hs u (hu.trans (Nat.lt_succ_self _))) (a.r.arc_right i)]
  · have hh := hw.2
    unfold radiusTime at *
    linarith only [hh]
  · unfold radiusTime
    linarith only [pow_le_pow_left₀ (Real.exp_pos _).le hl 2,sq_nonneg (Real.exp u)]

end PointCut
end Critical.Shield.Method


import Critical.RadialReading

/-! The preceding radius lies above the microscopic face even at the
largest allowed ratio of consecutive lengths. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialTimeFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))




theorem AdmissibleRecord.times (h : AdmissibleRecord W φ q m L B J a) (hb : 2*β ≤ 1) :
    a.r.logPoint 0 ≤ -β*(2*a.i.length) ∧ a.r.logPoint a.r.k = -β*a.i.length := by
  refine ⟨?_,?_⟩
  · obtain ⟨N,p,r,h,_,_,_,_,_,_,rfl⟩ := h
    change r.logPoint 0 ≤ -β*(2*p.i.length)
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),r.start]
    have hm := Seed.micro_top h.hl h.hb hb p.i.length_pos.le (le_refl p.i.length)
    rw [Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (micro_pos h.hl h.hb p.i)),
      Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le,hm.trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    congr 1
    ring
  · rw [MeanPath.final_radius]
    obtain ⟨N,p,r,_,_,_,_,_,_,_,rfl⟩ := h
    change -β*N = -β*p.i.length
    rw [p.size.length]

end Critical.Shield.Method

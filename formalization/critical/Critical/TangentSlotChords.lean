import Critical.TangentSlotLifting
import Critical.TangentSlotBill
import Critical.OriginLocalRate
import Critical.AnnulusLeg

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotChordsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance slotChordsMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotChordsBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

theorem visible_tape (hz : h.Accurate (j+1) z) (l : Fin (j+2)) (x : UnitTorus) :
    (slotTape z l x).re = (h.tape (j+1) z l).val x := by
  rw [hz l]
  obtain ⟨l,hl⟩ := l
  cases l with
  | zero =>
    simp only [restoredTape,Function.comp_apply,Method.data,Method.entry,restore_field,channels,
      if_true,realSample,ContinuousMap.coe_mk]
  | succ k =>
    simp only [restoredTape,Function.comp_apply,Method.data,Method.entry,channels,Nat.succ_ne_zero,
      if_false,realSample,ContinuousMap.coe_mk,restore]

theorem visible_increment {u v z' : ℕ → Ω}
    (hu : h.Accurate (j+1) u) (hv : h.Accurate (j+1) v)
    (hz : h.Accurate (j+1) z) (hz' : h.Accurate (j+1) z')
    (he : h.tape (j+1) u - h.tape (j+1) z = h.tape (j+1) v - h.tape (j+1) z')
    {x : UnitTorus} {R : ℝ} (hm : matchOn j (slotTape z) (slotTape z') x R) :
    matchOn j (slotTape u) (slotTape v) x R := by
  intro l t ht
  have hh := hm l t ht
  rw [h.visible_tape hu,h.visible_tape hv]
  rw [h.visible_tape hz,h.visible_tape hz'] at hh
  have hh' : (h.tape (j+1) u l).val t - (h.tape (j+1) z l).val t =
      (h.tape (j+1) v l).val t - (h.tape (j+1) z' l).val t :=
    congrArg (fun p : (h.channels (j+1) l).signal => p.val t) (congrFun he l)
  exact sub_left_inj.mp (hh ▸ hh')

theorem match_potential {z' : ℕ → Ω} {x : UnitTorus} {R : ℝ}
    (hm : matchOn j (slotTape z) (slotTape z') x (R + m.cost s.grid ⌊A⌋₊ j))
    {f : UnitTorusL2} (hf : Inside f x R) :
    s.potentialAt j w z f = s.potentialAt j w z' f := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  rw [← h.play_current,← h.play_current]
  exact m.interior_action h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j hn j hm f hf

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Joint noise derivatives on a supported input depend only on the visible tape.
The two samples follow equal perturbations at each step of the difference quotient. -/
theorem match_rate (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k)
    (U : Set UnitTorus) :
    ∀ᵐ p ∂twins W U, ∀ {x : UnitTorus} {R : ℝ},
      matchOn j (slotTape p.1) (slotTape p.2) x (R + m.cost s.grid ⌊A⌋₊ j) →
      ∀ d : H, ∀ f : UnitTorusL2, Inside f x R →
      h.jointRate π j p.1 d f = h.jointRate π j p.2 d f := by
  have hg := (h.accurate (j+1)).and (h.observed π hj)
  have he := Twin.first ν₀ (OffBall.rawInfo W U).le
  have hf := Twin.second ν₀ (OffBall.rawInfo W U).le
  filter_upwards [he.quasiMeasurePreserving.ae hg,hf.quasiMeasurePreserving.ae hg,
    paired_chords (h.measured_tape (j+1)) (h.shifts_tape (j+1)) he hf hg] with p hz hz' hr
  intro x R hm d f hh
  obtain ⟨r,u,v,ht,hu,ha,hb,hc⟩ := hr (h.combined π (j+1) d)
  have ha' := h.leg hj hz.2 (fun n => (hu n).1.2) ht
    (h.previous (j:=j) (π:=π) (d:=d) (a:=u) (z:=p.1) ha)
  have hb' := h.leg hj hz'.2 (fun n => (hu n).2.2) ht
    (h.previous (j:=j) (π:=π) (d:=d) (a:=v) (z:=p.2) hb)
  apply ext_inner_right ℂ
  intro g
  refine tendsto_nhds_unique ((ha'.slope f g).congr fun n => ?_) (hb'.slope f g)
  have hm' := h.visible_increment (hu n).1.1 (hu n).2.1 hz.1 hz'.1 (hc n) hm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    h.match_potential hm hh,h.match_potential hm' hh]

end Room
end Gauge
end Critical.Shield.Method.Vary


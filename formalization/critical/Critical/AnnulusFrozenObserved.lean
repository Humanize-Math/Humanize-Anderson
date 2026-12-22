import Critical.AnnulusFrozenTests
import Critical.AnnulusFrozenNative
import Critical.TransitHeatFarActivation
import Critical.TransitLockedContact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenObservedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}

theorem Room.frozen_active (h : s.Room w) (hw : -w.1 = A)
    (hx : Trajectory.Body.Safe β J A w.2.1)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hg : LockedTests W φ (s.lockedSample w.2.1) (s.grid.firstFace y) κ H)
    (hy : s.grid.firstFace y ≤ s.grid.k) :
    ∀ l < s.grid.firstFace y, ∀ i, (ν₀).real (h.frozenCell l i) ≤ Real.exp ((12/5)*y) := by
  intro l hl i
  have hp : w ∈ Plate β (J/2) A := by
    refine ⟨hw.ge,hw.le.trans (Nat.lt_floor_add_one _).le,?_⟩
    rwa [hw,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have he : s.lockedFixed h.pos w.2.1 = s.lockedSample w.2.1 := by
    rw [s.locked_fixed_rolling hw.ge,hw,s.locked_rolling_at_base]
  rw [←he] at hg
  have hh := (hg.trusted l hl).safe i
  change (supply P).real
    {z | m.alarm s.grid h.symbol ⌊h.data.i.length⌋₊ l ((s.lockedFixed h.pos w.2.1).pre l)
      ((s.grid.tiles l).center i) z}
      ≤ Seed.deviation (s.fixedCourse h.pos w.2.1).i (s.fixedCourse h.pos w.2.1).x
        s.startTime (s.grid.t (l+1)) at hh
  have h₁ : h.data.i.length = A := (record_length h.pos w.2.1).trans hw
  rw [h₁,h.locked_stage] at hh
  rw [Room.frozenCell,m.readMask_real]
  have h₂ : s.grid.logPoint (l+1) ≤ y :=
    (lt_of_not_ge fun hu => not_le.mpr hl (s.grid.first_le hu)).le
  refine le_trans (measureReal_mono ?_) (hh.trans
    (h.alarm_sharp hp (by linarith only [s.large]) ht (by rw [hw]) (hl.trans_le hy) h₂))
  intro z hz
  exact Frozen.alarm_le m s.grid h.frozen_above (h.frozenStage l)
    (h.frozen_lower (hl.trans_le hy).le z _ (s.grid.step l (hl.trans_le hy)).1
      (s.grid.drift l (hl.trans_le hy)).2)
    (m.alarms W s.grid _ s.rolling_good.2.1.1 h.source l i hz)

theorem locked_regular_sample (s : Gauge W φ m B A) {x : State}
    (h : Trajectory.Body.Safe β J A x) : Regular (s.lockedSample x) := by
  let p := record s.pos x
  exact Method.locked_regular W φ m (matrixCube_of_upper p.symm p.cube)
    (s.start x).good.2.1.1 (s.mesh x) (s.fits_at x) (s.start x) (principal s.pos x h s.large)
    (point_mass p.size.length p.mass) (by
      rw [record_length,(values s.pos x h.toInside).2.2,clock_eq s.pos x h.toInside]
      exact h.clock)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Room.frozen_cells (h : s.Room w) (hw : -w.1 = A)
    (hx : Trajectory.Body.Safe β J A w.2.1) (hκ : 0 < κ)
    (hQ : Q ≤ H) (hQ' : 0 ≤ Q)
    (hg : LockedTests W φ (s.lockedSample w.2.1) k κ H)
    (hy : k ≤ s.grid.k) : h.FrozenCells k κ Q := by
  intro l hl hp
  let p := record s.pos w.2.1
  let G := matrixCube_of_upper p.symm p.cube
  have he : p.i.length = A := record_length _ _
  let r := s.mesh w.2.1
  obtain ⟨hk,ht⟩ := s.mesh_eq w.2.1
  have hs : m.padding φ p.i r 0 ≤ κ*Real.sqrt (r.t (l+1)) := by
    have hu : p.i.ε = Real.exp (-p.i.length) := by
      rw [Real.exp_neg,show Real.exp p.i.length = 1/p.i.ε from Real.exp_log
        (one_div_pos.mpr p.i.positive),one_div,inv_inv]
    unfold r
    rw [padding,ht,hu,he]
    exact hp
  let hn := (s.start w.2.1).good.2.1.1
  have hh := locked_crop G hn r l hl ((hl.trans_le hy).trans_eq hk.symm)
    hκ hQ hg (s.locked_regular_sample hx) hs
  refine hh.shift (congrFun ht (l+1)) ?_ hκ.le hQ' he.ge
  exact funext fun z => frozen_coupled_mask s hn (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) he)
    h hw r ht hk z l (hl.trans_le hy)

end Gauge
end Critical.Shield.Method.Vary

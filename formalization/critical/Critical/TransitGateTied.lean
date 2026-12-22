import Critical.TransitGateReturn
import Critical.RollingMargin

/-! Transfer from the longer schedule at a shared terminal face.
The comparison uses the common pre-insertion face even when the
shorter schedule has more than one insertion there. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateTiedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}




variable {b : Course (Space Ω) m} {S : ℝ}

theorem Sync.return_margin (h : Sync b a)
    (hi : Inward a P R S) (hy : y ≤ b.r.logPoint b.r.k) (hw : Margin b P y R) :
    Through a P y R := by
  have hh : Sync a b :=
    ⟨h.input.symm,h.start.symm,h.symbol.symm,
      fun i he => (h.phase i fun l hl => (he l hl).symm).symm⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro t ht hty
    have hc : withinCap a P (S*a.i.variance) j := by
      intro k hk u hu
      have he := hu.2.trans ((a.r.logPoint_mono hk).trans (ht.1.trans hty))
      exact (ih k hk (hk.le.trans hj) u hu he).trans_lt
        (mul_lt_mul_of_pos_right (by linarith only [hi.gap,hi.large]) a.i.variance_pos)
    obtain ⟨l,hl,hm,hb⟩ := hh.common hi.reliable.1 hj (hi.reliable.2 _ hj hc) ht (hty.trans hy)
    have hu := hw l hl t hm hty
    rw [h.input] at hu
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hb,hu,
      mul_le_mul_of_nonneg_right hi.large a.i.variance_pos.le,a.i.variance_pos]

theorem Gauge.from_rolling (s : Gauge W φ m B N) (v : Gauge W φ m B M) (x : State)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (hy : y ≤ -β*M)
    (hi : Inward (v.sample x) P R S) (hu : Margin (s.rolling M x) P y R) :
    Through (v.sample x) P y R := by
  refine Sync.return_margin (s.rolling_sync v x hl he) hi ?_ hu
  rw [final_radius]
  exact hy.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))

end Critical.Shield.Method.Vary

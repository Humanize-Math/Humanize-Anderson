import Critical.AnnulusFrozenChecks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenNativeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Only observations on the grid built at the true length are
required.  In particular there is no one-sided endpoint hypothesis. -/
def FrozenNative (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    (n f : ℕ) (κ H Q : ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∀ {g : Gauge W φ m B M} {w : Input} {y : ℝ}
    (h : g.Room w), -w.1 = M → Trajectory.Body.Safe β J M w.2.1 →
    -M/100 ≤ y → y < -β*M → Through (g.lockedSample w.2.1) P y R →
    h.FrozenChecks y n f κ H Q

variable {R κ H Q : ℝ} {n f : ℕ}

theorem FrozenNative.rolling (h : FrozenNative W φ m B (2*J) (2*R) n f κ H Q)
    (hj : 0 < J) (hr : 0 < R) (hκ : 0 ≤ κ) (hh : 0 ≤ H) (hq : 0 ≤ Q)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ} (_p : s.Shot y)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u),
    w ∈ Plate β J A → -A/100 ≤ y → y < -β*(A+1) →
    Through (s.lockedRolling (-w.1) w.2.1) P y R →
    hw.self_of_nhds.FrozenChecks y n f κ H Q := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Filter.Eventually.and hg h)
  filter_upwards [account W φ m B,eventually_ge_atTop M,eventually_gt_atTop (64*(2*J))]
    with A ha hm hA s w y p hw hp hy he hs
  refine hw.self_of_nhds.frozen_closed_checks (ha s) p ?_
  refine (locked_dense_modes hw hj hA hr hp hs).mono ?_
  rintro u ⟨a,hl,hf,hu,hc⟩
  obtain ⟨⟨g⟩,hd⟩ := hM _ (hm.trans hl)
  have hu' : -u.1 ≤ A+1 := by
    refine le_trans ?_ (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    rw [←hf]
    exact (Nat.lt_floor_add_one _).le
  have ht := he.trans_le (mul_le_mul_of_nonpos_left hu' (neg_nonpos.mpr q.beta.le))
  have hc' := (s.locked_through g u.2.1 hl hf ht).mp hc
  exact ⟨a,a.frozen_shift_checks g p hl hf ht.le hκ hh hq
    (hd (a.aligned g hf) rfl hu (by linarith only [hl,hy]) ht hc')⟩

end Gauge
end Critical.Shield.Method.Vary

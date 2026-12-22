import Critical.TransitHeatHistory
import Critical.AnnulusFrozenClosed
import Critical.RollingThrough

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


variable {M : ℝ} {g : Gauge W φ m B M}

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

private theorem matching_phase {t u n n' : ℝ} (r : Mesh q.setup A t)
    (p : Mesh q.setup M u) (hn : 0 < n) (hn' : 0 < n')
    (a : RealAxis.HeatSymbol) (d : Sample (Space Ω))
    (he : t = u) (hh : n = n') (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (m.rule W r a n) d j = VaryMass.phase p hn' (m.rule W p a n') d j := by
  subst u n'
  exact Sync.phases hn a d W m ht

theorem Room.frozen_aligned_phase (h : s.Room w) (h' : g.Room w)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) (ht : ∀ l ≤ j, s.grid.t l = g.grid.t l) :
    h.frozenStage j = h'.frozenStage j := by
  exact matching_phase (m := m) (W := W) s.grid g.grid s.rolling_good.2.1.1
    g.rolling_good.2.1.1 (decisionMatrix) h.source (matching_start s g hf)
    (congrArg (Nat.cast : ℕ → ℝ) hf.symm) ht

private theorem matching_decision {t u n n' : ℝ} (ht : 0 < t) (hu : 0 < u)
    (a : RealAxis.HeatSymbol) {b b' : Sample (Space Ω)}
    (he : t = u) (hf : n = n') (hb : b = b') :
    Sync.decision W m a j ht n b = Sync.decision W m a j hu n' b' := by
  subst u n' b'
  rfl

theorem Room.frozen_aligned_mask (h : s.Room w) (h' : g.Room w)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) (ht : ∀ l ≤ j+1, s.grid.t l = g.grid.t l)
    (z : ℕ → Ω) : h.frozenMask j z = h'.frozenMask j z := by
  have he := h.frozen_aligned_phase (j := j) h' hf (fun l hl => ht l (Nat.le_succ_of_le hl))
  exact congrFun (matching_decision (W := W) (m := m) (j := j)
    (s.grid.pos _) (g.grid.pos _) (decisionMatrix) (ht _ le_rfl)
    (congrArg (Nat.cast : ℕ → ℝ) hf.symm) he) (restore W z)


variable {y : ℝ} {k n d : ℕ}

theorem Room.frozen_transfer_history (h : s.Room w) (h' : g.Room w)
    (hl : A ≤ M) (hf : ⌊M⌋₊ = ⌊A⌋₊) (hk : k < g.grid.k)
    (ht : ∀ l ≤ k+1, s.grid.t l = g.grid.t l) {z : ℕ → Ω}
    (his : Cloud.CompactPast g.grid (fun l => h'.frozenMask l z) k n d M) :
    Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n d A := by
  intro j hj _ x
  obtain ⟨t,htt,hts⟩ := his j hj (hj.trans_lt hk) x
  refine ⟨t,htt,?_⟩
  intro l hl' hd y hy hne
  have he := ht (j+1) (Nat.succ_le_succ hj)
  have he' := ht (l+1) (Nat.succ_le_succ (hl'.le.trans hj))
  change h.frozenMask l z y ≠ 0 at hne
  rw [h.frozen_aligned_mask h' hf (fun a ha => ht a (ha.trans (Nat.succ_le_succ (hl'.le.trans hj))))] at hne
  rw [he,he'] at hd
  rw [he] at hy
  exact hts l hl' (hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ s.pos.le hl _) (g.grid.pos _).le))
    y (hy.trans (mul_le_mul_of_nonneg_right (add_le_add
      (pow_le_pow_left₀ s.pos.le hl _) le_rfl) (Real.sqrt_nonneg _))) hne

theorem Room.frozen_history_before (h : s.Room w) (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) (hk : k < s.grid.firstFace y) {z : ℕ → Ω}
    (his : Cloud.CompactPast g.grid (fun l => (h.aligned g hf).frozenMask l z) k n d (-w.1)) :
    Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n d A := by
  obtain ⟨he,hb,ht⟩ := same_faces s p g hf hy
  exact h.frozen_transfer_history _ hl hf (hk.trans_le (he.trans_le hb))
    (fun l h => ht _ (h.trans hk)) his


end Gauge
end Critical.Shield.Method.Vary

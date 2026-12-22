import Critical.TransitHeatRolling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatHistoryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {M y : ℝ} {g : Gauge W φ m B M} {k n d : ℕ}

theorem Room.transfer_history (h : s.Room w) (h' : g.Room w)
    (hl : A ≤ M) (hf : ⌊M⌋₊ = ⌊A⌋₊) (hk : k < g.grid.k)
    (ht : ∀ l ≤ k+1, s.grid.t l = g.grid.t l) {z : ℕ → Ω}
    (his : Cloud.CompactPast g.grid (fun l => h'.mask l z) k n d M) :
    Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A := by
  intro j hj _ x
  obtain ⟨t,htt,hts⟩ := his j hj (hj.trans_lt hk) x
  refine ⟨t,htt,?_⟩
  intro l hl' hd y hy hne
  have he := ht (j+1) (Nat.succ_le_succ hj)
  have he' := ht (l+1) (Nat.succ_le_succ (hl'.le.trans hj))
  change h.mask l z y ≠ 0 at hne
  rw [h.aligned_mask h' hf (fun a ha => ht a (ha.trans (Nat.succ_le_succ (hl'.le.trans hj))))] at hne
  rw [he,he'] at hd
  rw [he] at hy
  exact hts l hl' (hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ s.pos.le hl _) (g.grid.pos _).le))
    y (hy.trans (mul_le_mul_of_nonneg_right (add_le_add
      (pow_le_pow_left₀ s.pos.le hl _) le_rfl) (Real.sqrt_nonneg _))) hne

theorem same_faces (s : Gauge W φ m B A) (p : s.Shot y) (g : Gauge W φ m B M)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) (hy : y ≤ -β*M) :
    s.grid.firstFace y = g.grid.firstFace y ∧ g.grid.firstFace y ≤ g.grid.k ∧
    ∀ l ≤ s.grid.firstFace y, s.grid.t l = g.grid.t l := by
  have hb : y ≤ g.grid.logPoint g.grid.k := by
    rw [Mesh.logPoint,min_self,g.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    exact hy.trans_eq (by ring)
  have hs := (s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1
  have ht := matching_start s g hf
  obtain ⟨he,h⟩ := s.grid.first_match g.grid ht hs (p.arc.2.trans (s.grid.log_terminal _)) hb
  have h₀ : g.grid.logPoint 0 ≤ y := by simpa only [Mesh.logPoint,Nat.zero_min,s.grid.start,
    g.grid.start,ht] using hs
  exact ⟨he,(g.grid.first_spec h₀ hb).1,h⟩

theorem Room.history_before (h : s.Room w) (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) (hk : k < s.grid.firstFace y) {z : ℕ → Ω}
    (his : Cloud.CompactPast g.grid (fun l => (h.aligned g hf).mask l z) k n d (-w.1)) :
    Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A := by
  obtain ⟨he,hb,ht⟩ := same_faces s p g hf hy
  exact h.transfer_history _ hl hf (hk.trans_le (he.trans_le hb))
    (fun l h => ht _ (h.trans hk)) his


end Gauge
end Critical.Shield.Method.Vary

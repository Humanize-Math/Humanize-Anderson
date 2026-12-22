import Critical.AnnulusFrozenSync
import Critical.AnnulusFrozenRamp
import Critical.AnnulusFrozenDiscount
import Critical.TransitCloudPadded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenChecksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room



/-- Three tests before a face. No margin is imposed on the time
relative to the preceding insertion. -/
structure FrozenChecks (h : s.Room w) (y : ℝ) (n f : ℕ) (κ H Q : ℝ) : Prop where
  active : ∀ l < s.grid.firstFace y, ∀ i,
    (ν₀).real (h.frozenCell l i) ≤ Real.exp ((12/5)*y)
  cells : h.FrozenCells (s.grid.firstFace y) κ H
  rare : ∀ k < s.grid.firstFace y, (ν₀).real (h.frozenCloud k n f) ≤ Real.exp (-Q*A)

variable {y M κ H Q : ℝ} {n f : ℕ} {h : s.Room w}

private theorem active_move {t t' U : ℝ} {ht : 0 < t} {ht' : 0 < t'}
    {F G : (ℕ → Ω) → C(UnitTorus,ℝ)} (ht₀ : t = t') (hF : F = G)
    (hu : ∀ i, (ν₀).real (activatedAt ht' G i) ≤ U) :
    ∀ i, (ν₀).real (activatedAt ht F i) ≤ U := by
  subst t' G
  exact hu

theorem frozen_shift_checks (g : Gauge W φ m B (-w.1)) (h : s.Room w)
    (p : s.Shot y) (ha : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) (hκ : 0 ≤ κ) (hh : 0 ≤ H) (hq : 0 ≤ Q)
    (hs : (h.aligned g hf).FrozenChecks y n f κ H Q) :
    h.FrozenChecks y n f κ H Q := by
  obtain ⟨he,hb,ht⟩ := same_faces s p g hf hy
  have heq (l : ℕ) (hl : l < s.grid.firstFace y) :
      h.frozenMask l = (h.aligned g hf).frozenMask l :=
    funext fun z => h.frozen_aligned_mask (h.aligned g hf) hf
      (fun r hr => ht r (hr.trans hl)) z
  constructor
  · intro l hl
    have hu := hs.active l (hl.trans_eq he)
    simp_rw [Room.frozenCell_eq] at hu ⊢
    exact active_move (ht (l+1) hl) (heq l hl) hu
  · intro l hl h₀
    have hb' : g.buffer ≤ κ*Real.sqrt (g.grid.t (l+1)) := by
      rw [←ht _ hl]
      exact (s.buffer_le g ha (ht _ (by omega))).trans h₀
    exact (hs.cells l (hl.trans_eq he) hb').shift (ht _ hl).symm
      (heq l hl).symm hκ hh ha
  · intro k hk
    refine (measureReal_mono ?_).trans ((hs.rare k (hk.trans_eq he)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hq))))
    exact fun z hz hu => hz (h.frozen_history_before p g ha hf hy hk hu)

theorem frozen_closed_checks (h : s.Room w) {Y : ℝ} (ha : s.Account Y) (p : s.Shot y)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, g.FrozenChecks y n f κ H Q) :
    h.FrozenChecks y n f κ H Q := by
  constructor
  · intro l hl i
    refine h.frozen_cell_closed (Real.exp_pos _).le ha (hl.trans_le p.bound) i (hh.mono ?_)
    rintro u ⟨g,hg⟩
    exact ⟨g,hg.active l hl i⟩
  · intro l hl hb
    refine h.frozen_crop_closed ha (hl.trans_le p.bound) (hh.mono ?_)
    rintro u ⟨g,hg⟩
    exact ⟨g,hg.cells l hl hb⟩
  · intro k hk
    refine h.frozen_cloud_closed (Real.exp_pos _).le ha (hk.trans_le p.bound) (hh.mono ?_)
    rintro u ⟨g,hg⟩
    exact ⟨g,hg.rare k hk⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

import Critical.SeedInsert
import Critical.SeedSite
import Critical.SeedCover

/-! A continuous random amplitude at each radius gives all operators
of the partial insertion. No cell labels, cutoffs or intermediate
operators have to be chosen as part of the probabilistic estimates. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {β τ N : ℝ} {s : Setup β}
  {w t : ℝ} {r : Mesh s N τ}

def Cover.region (p : Cover w) (a : ℝ) (i : Fin p.n) :=
  Metric.ball (p.center i) (a*w)

theorem Cover.in_region (p : Cover w) (hw : 0 < w) {a : ℝ} (ha : 1 < a) (z : UnitTorus) :
    z ∈ p.region a (p.label z) :=
  Metric.mem_ball.mpr ((p.near z).trans_lt (lt_mul_of_one_lt_left hw ha))

def Mesh.tiles (r : Mesh s N τ) (j : ℕ) : Cover (Real.sqrt (r.t (j+1))) :=
  (cover (Real.sqrt_pos.mpr (r.pos _))).some

structure Paint (Z : Type) [MeasurableSpace Z] where
  m : ℕ → Z → C(UnitTorus, ℝ)
  meas : ∀ j, @Measurable _ _ _ (borel _) (m j)
  range : ∀ j ω z, m j ω z ∈ Set.Icc (0:ℝ) 1

namespace Paint
variable (p : Paint Z) (r : Mesh s N τ)

def masks : Masks Z where
  cells j := (r.tiles j).n
  cell j := {
    label := (r.tiles j).label
    label_meas := (r.tiles j).meas
    m := p.m j
    m_meas := p.meas j
    range := p.range j }

def flow {n : ℝ} (hn : 0 < n) := (p.masks r).flow r hn

theorem active_iff (j : ℕ) (i : Fin (r.tiles j).n) (ω : Z) :
    ω ∈ ((p.masks r).cell j).event i ↔
      ∃ z, (r.tiles j).label z = i ∧ p.m j ω z ≠ 0 := Iff.rfl

theorem full {n : ℝ} (hn : 0 < n) (d : Sample Z) (j : ℕ) (ω : Z) :
    (((p.flow r hn).layer d j).full ω).K = Screen.multiplication (p.m j ω) :=
  (p.masks r).full r hn d j ω

end Paint

theorem count_small {n : ℕ} {t : ℝ} (ht : 0 < t)
    (h : (n:ℝ)*Real.sqrt t^4 ≤ 1) : (n:ℝ)*t^2 ≤ 1 := by
  rwa [show Real.sqrt t^4 = t^2 by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]] at h

theorem count_half {n : ℕ} {t : ℝ} (ht : 0 < t)
    (h : (n:ℝ)*Real.sqrt t^4 ≤ 1) : (n:ℝ)*Real.sqrt (t/2)^4 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (half_le_self ht.le)) 4) (Nat.cast_nonneg _)).trans h

end Critical.Seed

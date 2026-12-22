import Critical.TransitArcVisitRates
import Critical.TransitSparseBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitSiteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



theorem Visit.at_station (h : Visit W φ m B J V N M L n a b w)
    (hi : w.1 ∈ Ioo a b) (hn : 6 ≤ N) (hj : 0 ≤ J) (hv : 0 ≤ V)
    (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000)
    (hc : Core W φ m.half B J V (N/3))
    (g : Gauge W φ m.half B (-w.1))
    (z : Station W φ m B γ N n) (hw : z.gauge.Room w) :
    -Critical.Budget.a*(n:ℝ) ≤ -γ*N ∧ -γ*N ≤ -(d.s.β/2)*(n:ℝ) ∧
    w ∈ Plate (d.s.β/2) J n ∧ z.gauge.BeforeShot w (-γ*N) (2*V) ∧
    hw.Exclusion (z.gauge.grid.firstFace (-γ*N)) (crudePrice m.half) ∧
    hw.LateCells (z.gauge.grid.firstFace (-γ*N)) (Real.exp ((12/5)*(-γ*N))) := by
  obtain ⟨hl,hr,hL⟩ := h.open_range hi
  have hp := (le_max_right M (n:ℝ)).trans_lt hl
  have hf : ⌊-w.1⌋₊ = ⌊(n:ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    exact (Nat.floor_eq_iff g.pos.le).mpr ⟨hp.le,hr⟩
  have h₀ : 0 ≤ N := by linarith only [hn]
  have hy : -γ*N ≤ -d.s.β*L := by
    linarith only [mul_le_mul_of_nonneg_right hb h₀,mul_le_mul_of_nonneg_left h.high s.beta.le]
  have ht : -γ*N < -(d.s.β/2)*(-w.1) := by
    linarith only [hy,mul_le_mul_of_nonneg_left hL.le s.beta.le,mul_pos s.beta g.pos]
  refine ⟨?_,ht.le.trans (mul_le_mul_of_nonpos_left hp.le (neg_nonpos.mpr (half_pos s.beta).le)),
    ?_,?_,h.excluded hi hn hv hb hc g z hw,hw.before_cells ht.le⟩
  · unfold Critical.Budget.a
    linarith only [(h.scale_range hn).1,mul_le_mul_of_nonneg_right hu h₀,h₀]
  · have hs := h.current.safe
    refine ⟨hp.le,by rw [Nat.floor_natCast]; exact hr.le,hs.toInside,hs.bound.trans_le ?_,hs.clock,hs.small⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hj]) (sq_nonneg _)) (sq_nonneg _)
  · intro j hj t ha ht'
    apply (z.gauge.ratio_le w j t _).mpr
    have hs : Through (g.sample w.2.1) P t (2*V) := by
      intro i hi u h₁ h₂
      refine (h.current.early g i hi u h₁ (h₂.trans (ht'.le.trans hy))).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hv]) (g.sample w.2.1).i.variance_pos.le
    exact ((z.gauge.through g w.2.1 hp.le hf (ht'.trans ht)).mpr hs) j hj t ha le_rfl

end Batch
end Critical.Shield.Method.Vary

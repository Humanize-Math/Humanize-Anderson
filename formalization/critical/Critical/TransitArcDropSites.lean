import Critical.FastDropFiber

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace GridDrop
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}

  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

open Meter.Drop

variable {ρ : ℝ} {cells : Cover ρ} {ι : Cutoff} {n : ℕ} {τ : ℝ}
  {grid : Mesh q.setup N τ}

variable {d : Budget ρ} {X : Fin cells.n → (ℕ → Ω) → ℝ}


private theorem integral_of_uniform {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hb : ∀ z, |f z| ≤ M) (l : ℕ) :
    (∫ z, (f z)^(2*l) ∂μ) ≤ M^(2*l) := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z => by
    rw [pow_mul]; positivity) (integrable_const (M^(2*l))) (Eventually.of_forall fun z => ?_)).trans_eq
    (by simp)
  have he := pow_le_pow_left₀ (abs_nonneg _) (hb z) (2*l)
  rwa [pow_mul,sq_abs,← pow_mul] at he

theorem Sites.remote (h : Sites d W φ m ι grid n cells X) (hk : 0 < d.K) (he : 0 < d.E) :
    Remote d cells law₀ X := by
  let T := m.restoredTape W φ ι grid n
  have ht := m.restoredTape_meas W φ ι grid n
  refine ⟨hk,he,fun i => ?_,fun i z => ?_,h.moment,?_⟩
  · rw [funext (h.code i)]
    exact (h.meas i).comp ht
  · rw [h.code]
    exact h.bound i _
  intro i j hij
  let a := cells.center i
  let b := cells.center j
  let R := dist a b / 8
  have hr : d.H*ρ/8 ≤ R := div_le_div_of_nonneg_right hij (by norm_num)
  have hp : 0 < R := (div_pos (mul_pos d.sep d.lower) (by norm_num : (0:ℝ) < 8)).trans_le hr
  let Y (i) (u : Tape n) := h.F i (Alarm.splice (cells.center i) R R u)
  have hy (i) : Measurable (Y i) := (h.meas i).comp (Alarm.measurable_splice _ _ _)
  have hy' (i) : ∀ z, |(Y i ∘ T) z| ≤ d.K := fun z => h.bound i _
  have hm (i) : MemLp (Y i ∘ T) 2 law₀ :=
    MemLp.of_bound ((hy i).comp ht).aestronglyMeasurable d.K
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hy' i z)
  have hl (i) (z) : |X i z - (Y i ∘ T) z| ≤ Meter.Drop.tail d (dist a b) := by
    rw [h.code]
    refine (h.localize i R hr (T z) _ (splice_inner hp _)).trans ?_
    unfold Meter.Drop.tail
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d.small
    have hz : d.H ≤ dist a b / ρ := (le_div_iff₀ d.lower).mpr hij
    rw [show R/ρ = (dist a b/ρ)/8 by unfold R; ring]
    linarith only [mul_le_mul_of_nonneg_left hz d.decay.le]
  refine ⟨Y i ∘ T,Y j ∘ T,hm i,hm j,?_,integral_of_uniform (hy' i) 1,
    integral_of_uniform (f := fun z => X i z - (Y i ∘ T) z) (hl i) 1,
    integral_of_uniform (f := fun z => X j z - (Y j ∘ T) z) (hl j) 1⟩
  have hlocal (i) (u v : Tape n) (hv : ∀ l, ∀ x ∈ testing (R+R) (cells.center i),
      (u l x).re = (v l x).re) : Y i u = Y i v :=
    congrArg (h.F i) (splice_congr hp hv)
  let D := m.padding φ ι grid n
  have ht (x y : UnitTorus) (h : y ∈ testing (R+R) x) :
      Metric.closedBall y D ⊆ Metric.closedBall x (R+R+D) := by
    intro w hw
    exact Metric.mem_closedBall.mpr ((dist_triangle w y x).trans
      ((add_le_add (Metric.mem_closedBall.mp hw) (Metric.mem_closedBall.mp h)).trans
        (add_comm _ _).le))
  apply m.split_tape W φ ι grid n h.layer (A := testing (R+R) a) (B := testing (R+R) b)
    Metric.isClosed_closedBall.isCompact Metric.isClosed_closedBall.isCompact
    (ht a) (ht b) _ (hy i) (hy j) (hlocal i) (hlocal j)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have ha := Metric.mem_closedBall.mp hz
  have hc := Metric.mem_closedBall.mp hz'
  have hd : 8*D ≤ dist a b := h.pad.trans hij
  have hp' : 0 < dist a b := (mul_pos d.sep d.lower).trans_le hij
  rw [dist_comm z a] at ha
  unfold R at ha hc
  linarith only [ha,hc,hd,hp',dist_triangle a z b]

end GridDrop
end Critical.Shield.Method.Vary

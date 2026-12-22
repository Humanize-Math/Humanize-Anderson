import PaperAlignment.ShapeChordMesh
import Critical.MeterRecursion

/-! A common schedule for the secants of the local decision problem.
Only the shape of the initial multiplication changes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

def pinned (F : ShapeGauges W φ ψ m B A) (u : Shape) :=
  { F.chart u.val u.property with grid := F.grid }

theorem pinned_eq (F : ShapeGauges W φ ψ m B A) (u : Shape) :
    F.pinned u = F.chart u.val u.property := by
  unfold pinned
  rw [← F.shared u.val u.property]

def price (F : ShapeGauges W φ ψ m B A) (j : ℕ) :=
  (F.pinned ⟨0,le_rfl,zero_le_one⟩).stability j

theorem price_pos (F : ShapeGauges W φ ψ m B A) (j : ℕ) : 0 < F.price j :=
  (F.pinned ⟨0,le_rfl,zero_le_one⟩).stability_pos j

variable (h : (F.pinned r₀).Room w) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

private theorem tensor_dist (g : (F.pinned r₁).Room u) (i j : Fin 4) :
    |h.data.G i j - g.data.G i j| ≤ dist w u := by
  rw [Room.data,Room.data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2,
    G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  have hc := norm_le_pi_norm (w.2.1.2.2-u.2.1.2.2) (index i j)
  rw [← dist_eq_norm] at hc
  have hd : dist w.2.1 u.2.1 ≤ dist w u := by
    conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine hc.trans (le_trans ?_ hd)
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

include hj in
theorem joint_layer_comparison (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) {ε : ℝ} (hd : dist w u ≤ ε)
    (hv : ‖(F.pinned r₀).potentialAt j w z - (F.pinned r₁).potentialAt j u z‖ ≤ ε) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (ε*F.price j) := by
  rw [h.potential,g.potential] at hv
  have hh := Frozen.compare_fixed (b := h.stage j) (c := g.stage j) (z := restore W z)
    (hd₀) q.setup.small (F.grid.pos _) h.cube g.cube
    (h.kinetic_stage j) (g.kinetic_stage j) (g.gap hj z)
    (dist_nonneg.trans hd) (fun i k => (tensor_dist h g i k).trans hd)
    (h.decision_pick.trans g.decision_pick.symm) hv (g.bounded hj.le _)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl,h.decision_pick,
    show matrixHeat g.data.G g.cube = g.symbol from rfl,g.decision_pick] at hh
  exact hh

include hj in
theorem joint_layer_approximates (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) atTop (𝓝 ((F.pinned r₀).potentialAt j w z))) :
    Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
      (fun n => (ha n).layer j z) τ := by
  intro ε he
  let C := F.price j
  have hc : 0 < C := F.price_pos _
  have hp : 0 < ε/C := div_pos he hc
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hp)] with n hn hm
  have h₁ := joint_layer_comparison hj z (ha n) h hn.le hm.le
  rw [dist_comm] at hn
  rw [norm_sub_rev] at hm
  have h₂ := joint_layer_comparison hj z h (ha n) hn.le hm.le
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  exact ⟨h₂,h₁⟩

include hj in
theorem joint_layer_rates (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (decisionMatrix)
      ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.layer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*F.price j
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (F.price_pos _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := joint_layer_approximates h hj z ha ch.fst cp.fst 1 zero_lt_one
  have hy := joint_layer_approximates h hj z hb ch.snd cp.snd 1 zero_lt_one
  filter_upwards [hx,hy,ch.ne,ch.bound,cp.bound] with n hn hm ht ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(F.pinned (rₐ n)).potentialAt j (a n) z - (F.pinned (rᵦ n)).potentialAt j (b n) z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  have h₁ := joint_layer_comparison hj z (ha n) (hb n) hp hq
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  have h₂ := joint_layer_comparison hj z (hb n) (ha n) hp hq
  intro f
  rw [Local.rate,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  have he : 0 ≤ |θ n| * L * F.price j :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hl.le) (F.price_pos _).le
  unfold Local.energy C
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁ f,mul_le_mul_of_nonneg_left (hm.2 f) he],
    by linarith only [h₂ f,mul_le_mul_of_nonneg_left (hn.2 f) he]⟩


end ShapeGauges
end Critical.Shield.Method.Vary
end
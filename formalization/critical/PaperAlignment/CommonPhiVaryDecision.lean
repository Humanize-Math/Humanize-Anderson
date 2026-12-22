import PaperAlignment.CommonPhiVaryLayers

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryDecisionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

include hj in
theorem moving_layer_pair (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Above (matrixHeat (H n) (hH n)) ((ha n).layer j z) (matrixHeat (H n) (hH n)) ((hb n).layer j z) τ
        (|θ n| * C) ∧
      Above (matrixHeat (H n) (hH n)) ((hb n).layer j z) (matrixHeat (H n) (hH n)) ((ha n).layer j z) τ
        (|θ n| * C) := by
  let L := ‖v‖+1+(‖D‖+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*(stability s j),mul_nonneg hl.le (stability_pos s _).le,?_⟩
  filter_upwards [ch.bound,cp.bound] with n ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(ha n).phase j z - (hb n).phase j z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  rw [← mul_assoc]
  refine ⟨layer_comparison hj z (ha n) (hb n) hp hq,?_⟩
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  exact layer_comparison hj z (hb n) (ha n) hp hq

include hj in
theorem moving_node_bound (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : UnitTorus,
      |(ha n).output j z x - (hb n).output j z x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := moving_layer_pair h hj z ha hb ch cp
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hh := m.pos
  refine ⟨(L/m.H+L/(10*q.setup.δ))*(C*(2*m.H+1+6*(10*q.setup.δ))),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro x
  exact (decision_change (d := (ha n).stage j) (e := (hb n).stage j) (z := z)
    (s.grid.pos _) hd (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z)
    ((hb n).decision_gap hj z) hn.1 hn.2 (m.probes (Real.sqrt τ)) m.pos hL.le hS (m.width.B*Real.sqrt τ)
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x).trans_eq (by ring)

include hj hm in
theorem moving_ray_bound (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (r : ℝ) (x : UnitTorus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(ha n).ray j z r x - (hb n).ray j z r x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := moving_layer_pair h hj z ha hb ch cp
  have ht := (moving_local_pair h hj z hm hb ch.snd cp.snd).1 r x
  refine ⟨C*(|h.ray j z r x|+1),by positivity,?_⟩
  filter_upwards [hc,ht.abs.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
  have he := VaryMatrix.pair hn.1 hn.2 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z) ((hb n).decision_gap hj z) r x
  rw [← mul_assoc]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))

include hj hm in
theorem moving_output_limit (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (hs : h.Clean j z) (x : UnitTorus) :
    Tendsto (fun n => (θ n)⁻¹ • ((ha n).output j z x - (hb n).output j z x)) atTop
      (𝓝 (h.outputRate j z v D x)) := by
  let r := Real.sqrt τ
  let R := m.width.B*r
  have hc : Chord θ (fun n => (ha n).vector j z x) (fun n => (hb n).vector j z x)
      (h.vector j z x) (h.vectorRate j z v D x) :=
    Chord.finite ch.ne fun i => moving_local_chord h hj z hm ha hb ch cp
      (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  obtain ⟨C,hC,hh⟩ := moving_ray_bound h hj z hm ha hb ch cp R x
  have ht := hc.map (score_smooth.hasStrictFDerivAt (by simp))
  exact ht.decision_rate ((moving_local_pair h hj z hm ha ch.fst cp.fst).1 R x)
    ((moving_local_pair h hj z hm hb ch.snd cp.snd).1 R x) hC hh m.pos
    (mul_pos (by norm_num) q.setup.pos) (hs x)

end PhiPlane
end Critical.Shield.Prescribed

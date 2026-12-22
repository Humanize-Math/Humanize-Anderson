import PaperAlignment.SecantSite

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



theorem price_sqrt {X Y : KineticMatrix} {u : ℝ}
    (hx : matrixCube X (1/64)) (hy : matrixCube Y (1/64))
    (h : ∀ i j, |X i j - Y i j| ≤ u) :
    |Real.sqrt X.det - Real.sqrt Y.det| ≤ 36*u := by
  rcases le_total u (1/64) with h₀ | h₀
  · exact (root_lipschitz (fun i j => (hy i j).trans (by norm_num)) h₀ h).2
  have hc := det_control (by norm_num) (by norm_num) hx
  have hd := det_control (by norm_num) (by norm_num) hy
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hc,abs_le.mp hd,h₀]

theorem normalized_lip {Y X : KineticMatrix} {u a d : ℝ}
    (hn : 0 < N) (hx : matrixCube X (1/64)) (hy : matrixCube Y (1/64))
    (ha : 1/(8*N) ≤ a) (hd : 1/(8*N) ≤ d)
    (h : ∀ i j, |X i j - Y i j| ≤ u) (hv : |a-d| ≤ u) :
    ‖Secant.normalize N (Real.sqrt X.det/(d₀*a)) (entries X) -
      Secant.normalize N (Real.sqrt Y.det/(d₀*d)) (entries Y)‖ ≤
      ((36*(8*N) + 2*(8*N)^2)/d₀ + N)*u := by
  have hu := (abs_nonneg _).trans hv
  have h₀ := d₀_range.1
  have hm : ‖entries X - entries Y‖ ≤ u := by
    rw [pi_norm_le_iff_of_nonempty]
    intro k
    rw [Pi.sub_apply,entries,entries,sub_sub_sub_cancel_right,Real.norm_eq_abs]
    exact h _ _
  have hb : |Real.sqrt Y.det| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [abs_le.mp (det_control (by norm_num) (by norm_num) hy)]
  have he := TwoLoop.Physical.scalar_lipschitz (by positivity : 0 < 8*N)
    ha hd hb (price_sqrt hx hy h) hv
  simp only [Secant.normalize,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn]
  rw [add_mul]
  refine max_le (he.trans ?_)
    ((mul_le_mul_of_nonneg_left hm hn.le).trans (le_add_of_nonneg_left (by positivity)))
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
  ring

theorem reading_regular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ) (hb : 0 < B)
    (hβ : β ≤ 1/100000000) (he : 0 < ε) :
    ∀ᶠ N in atTop, PowerWindow W φ m B J R N (ε/2) →
      ∀ {L : ℝ} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b : State, ∃ E : ℝ≥0, LipschitzOnWith E (v.normalizedReadout N b) (v.ReadingDomain N J R ε b) := by
  filter_upwards [rooms W φ m B J R,eventually_ge_atTop (65536:ℝ)] with N hu hn
  intro hw L v hl ht b
  have hn' : 2 ≤ N := by linarith only [hn]
  have hN : 0 < N := by linarith
  obtain ⟨C,hC,h⟩ := (v.site_shot hb hβ hl ht).matrix_regular b
  have ha (x : State) (hx : x ∈ v.ReadingDomain N J R ε b) :
      v.Room (facePoint L x) ∧ Shot.Allows β (facePoint L x) b ∧ L ≤ -(facePoint L x).1 ∧
        matrixCube (v.frozenMatrix N (facePoint L x) b) (1/64) ∧
        1/(8*N) ≤ v.frozenVar N (facePoint L x) b := by
    have hs := chord_site hn' hl ht (by linarith only [hβ]) hx.1 hx.2.1
    have hy : L ≤ -(facePoint L x).1 := by simp [facePoint]
    have hz : -(facePoint L x).1 < (⌊L⌋₊:ℝ)+1 := by simpa [facePoint] using Nat.lt_floor_add_one L
    obtain ⟨hk,hb',hr⟩ := hw v rfl hl hy hz hs b (chord_distance hn' hl ht he hx.2.2)
    exact ⟨mem_of_mem_nhds (hu v rfl hl _ hy hs),
      ⟨hk.trans (by norm_num),fun i j => (hb' i j).trans (by linarith only [q.beta])⟩,hy,hr⟩
  let A := (36*(8*N) + 2*(8*N)^2)/d₀ + N
  have h₀ := d₀_range.1
  refine ⟨⟨A*C,by unfold A; positivity⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha x hx
  obtain ⟨h₆,h₇,h₈,h₉,h₁₀⟩ := ha z hz
  obtain ⟨hv,hm⟩ := h h₁ h₆ h₂ h₇ h₃ h₈
  have hd : dist (facePoint L x) (facePoint L z) = dist x z := by
    simp [facePoint,Prod.dist_eq,dist_nonneg]
  rw [dist_eq_norm]
  exact (normalized_lip hN h₄ h₉ h₅ h₁₀ hm hv).trans_eq (by rw [hd,←mul_assoc]; rfl)

end Gauge
end Critical.Shield.Method.Vary

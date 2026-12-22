import Critical.TransitHeatTilePrice
import Critical.TransitHeatDuo

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTilePanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)
namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j+1 < s.grid.k) (hy : y ∈ s.grid.arc (j+1))
    (hi : i < j) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans (Nat.lt_of_succ_lt hj))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def TilePanel (bad : Set (ℕ → Ω)) (f n : ℕ) : Prop :=
  ∃ pick : Fin (2*n+1) → ℕ,
    ∃ hp : ∀ i, pick i < j,
    (∀ i, A^f*s.grid.t (pick i+1) ≤ t₀ ∧ t₀ ≤ A^(f+2+2*(4*n))*s.grid.t (pick i+1)) ∧
    ∀ (a : ℝ) (X : Tangent.Match.Velocity MatrixData), X.1 = 1 →
      let v := direction (reverseVelocity a w.2.1.2.1 X)
      ‖v‖ ≤ Real.exp (8*A) → ∀ {U off}, WindowResponse h U off →
      (∀ i, ∀ l ∈ Finset.Ico (pick i) (j+1), off (l+1)) →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ i, (s.full_trial (lt_of_le_of_lt (hp i) (Nat.lt_of_succ_lt hj))).blockNorm h a X
        (U (pick i)) ≤ ENNReal.ofReal D) →
      ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ], μ ≤ (ν₀).restrict (h.safe (j+1)) →
      (∀ᵐ z ∂μ, z ∉ bad) → ∀ x : UnitTorus × UnitTorus, ∃ G : (ℕ → Ω) → ℝ,
      Cost μ G (tilePrice v A D) ∧
      ∀ᵐ z ∂μ, Shot.power (c₀) (sandwich (c₀) z v.2.1 (Shot.combined h v U z (j+1))) x ≤ G z

theorem tile_panel {b C ε κ D C' ε' : ℝ} {n l k f : ℕ}
    (ha : s.Account (Real.exp (2*A))) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hb : 0 < b) (hε : 0 ≤ ε)
    (hp : PreparedWindow s (f+2+2*(4*n)) (n+1) b K (heatReserve m) C ε D κ l)
    (hq : ArcWindow s (f+2+2*(4*n)+1) (2*n+3) (heatReserve m) C' ε')
    (hr : ∀ (v : Input) {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      ((2*n+1:ℕ):ℝ)*(A^((f+2+2*(4*n)+1+2)*(6*n+15))*gridPrice m v A D (Real.exp (2*A))
        (heatReserve m) P (j+1) (f+2+2*(4*n))) ≤ tilePrice v A D)
    (hk : j ≤ k) (hf : 2 ≤ f) (ht : A^(f+2+2*(4*n))*s.grid.t 0 ≤ t₀) :
    TilePanel h hj hy {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n (f+2+2*(4*n)) A}
      f n := by
  let d := f+2+2*(4*n)
  let p := (d+1+2)*(6*n+15)
  have ha' := s.pos
  have h₁ : 1 ≤ A := by linarith only [s.large]
  obtain ⟨pick,hu,hv⟩ := h.warm_rectangle (J := n) (d := f) (Nat.lt_of_succ_lt hj) hk hf ht
  refine ⟨pick,fun i => (hu i).1,fun i => (hu i).2,?_⟩
  intro a X hx v hh U off hU hO Z hZ hm μ _ hμ hbad x
  have hper : ∀ᵐ z ∂μ, ∃ i,
      ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Y : ℝ),
        h.Follows z v V (pick i) (j+1) → (∀ l ∈ Finset.Icc (pick i) (j+1), ‖V l‖ ≤ Y) →
        Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V (j+1))) x ≤
          A^p*h.tileCost hj (hu i).1 z v V x (heatReserve m) Y := by
    filter_upwards [hbad] with z hz
    have hg : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A := not_not.mp hz
    obtain ⟨i,hi⟩ := hv x.1 x.2 z hg
    refine ⟨i,?_⟩
    intro v V Y hm₁ hm₂
    exact h.tile_bound hj hy (hu i).1 z v V hε hb.le hp hq hk (hu i).2.2
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by omega : f ≠ 0))
        (s.grid.pos _).le).trans (hu i).2.1) hg x hi hm₁ hm₂
  obtain ⟨G,_,hG,hg⟩ := h.tile_envelope hj hy ha hA hw hx hh hU hμ pick
    (fun i => (hu i).1) (fun i => (hu i).2.2) hZ hm hO x hper
  rw [Fintype.card_fin] at hG
  have h₀ : μ.real univ ≤ 1 := (ENNReal.toReal_mono (measure_ne_top (ν₀) _)
    ((hμ.trans Measure.restrict_le_self) Set.univ)).trans (by simp)
  have hn : 0 ≤ μ.real univ := measureReal_nonneg
  refine ⟨G,hG.increase ?_ (hr v hZ hn h₀),hg⟩
  unfold gridPrice
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
    (wholePrice_nonneg ha'.le hZ (by unfold faceReserve; positivity)
      (by unfold faceReserve; positivity) hn)))

end Room

end Gauge
end Critical.Shield.Method.Vary

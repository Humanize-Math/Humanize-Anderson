import Critical.TransitHeatFarRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def LocalPanel (bad : Set (ℕ → Ω)) (f n : ℕ) (ρ : ℝ) : Prop :=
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
      (∀ᵐ z ∂μ, z ∉ bad) → ∀ x : UnitTorus × UnitTorus,
      District μ (fun z => Shot.power (c₀) (sandwich (c₀) z v.2.1 (Shot.combined h v U z (j+1))) x)
        (dist x.1 x.2 ≤ 3*A^2*Real.sqrt (c₀).S) (tilePrice 0 A D)
        (nearLoss (2*n+1) ((f+2+2*(4*n)+1+2)*(6*n+15)) A*‖kinetic v.2.1‖) ρ

theorem local_panel {b C ε κ D C' ε' : ℝ} {n l k f : ℕ}
    (ha : s.Account (Real.exp (2*A))) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hb : 0 < b) (hε : 0 ≤ ε)
    (hp : PreparedWindow s (f+2+2*(4*n)) (n+1) b K (heatReserve m) C ε D κ l)
    (hq : ArcWindow s (f+2+2*(4*n)+1) (2*n+3) (heatReserve m) C' ε')
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hFew : h.Few (j+1) (f+2+2*(4*n)) ρ)
    (hr : ∀ (v : Input) {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      ((2*n+1:ℕ):ℝ)*(A^((f+2+2*(4*n)+1+2)*(6*n+15))*gridPrice m v A D (Real.exp (2*A))
        (heatReserve m) P (j+1) (f+2+2*(4*n))) ≤ tilePrice 0 A D + nearLoss (2*n+1) ((f+2+2*(4*n)+1+2)*(6*n+15)) A*‖kinetic v.2.1‖*Real.sqrt P)
    (hr₀ : ∀ {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      ((2*n+1:ℕ):ℝ)*(8*(A^(f+2+2*(4*n)+1+2))^7*gridPrice m 0 A D (Real.exp (2*A))
        (heatReserve m) P (j+1) (f+2+2*(4*n))) ≤ tilePrice 0 A D)
    (hk : j ≤ k) (hf : 2 ≤ f) (ht : A^(f+2+2*(4*n))*s.grid.t 0 ≤ t₀) :
    LocalPanel h hj hy {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n (f+2+2*(4*n)) A}
      f n ρ := by
  let d := f+2+2*(4*n)
  let p := (d+1+2)*(6*n+15)
  have ha' := s.pos
  have h₁ : 1 ≤ A := by linarith only [s.large]
  obtain ⟨pick,hu,hv⟩ := h.warm_rectangle (J := n) (d := f) (Nat.lt_of_succ_lt hj) hk hf ht
  refine ⟨pick,fun i => (hu i).1,fun i => (hu i).2,?_⟩
  intro a X hx v hh U off hU hO Z hZ hm μ _ hμ hbad x
  have he {ξ : Measure (ℕ → Ω)} (hξ : ξ ≤ μ) : ξ.real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _)
      (((hξ.trans hμ).trans Measure.restrict_le_self) Set.univ)).trans ?_
    simp
  by_cases hclose : dist x.1 x.2 ≤ 3*A^2*Real.sqrt (c₀).S
  case neg =>
    apply District.far hρ
    choose G hGn hG he' using fun i => h.far_bill hj hy (hu i).1 ha hA hw hx hh hU hμ
      (hu i).2.2 ((mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by omega : f ≠ 0))
        (s.grid.pos _).le).trans (hu i).2.1) hZ (hm i) (hO i) x hq (lt_of_not_ge hclose)
    obtain ⟨F,_,hF,hf⟩ := finite_bill (V := fun z => Shot.power (c₀)
      (sandwich (c₀) z v.2.1 (Shot.combined h v U z (j+1))) x) hG hGn (by
        filter_upwards [hbad,ae_all_iff.mpr he'] with z hz hz'
        obtain ⟨i,hi⟩ := hv x.1 x.2 z (not_not.mp hz)
        exact ⟨i,hz' i hi⟩)
    rw [Fintype.card_fin] at hF
    refine ⟨F,hF.increase ?_ (hr₀ hZ measureReal_nonneg (he le_rfl)),hf⟩
    unfold gridPrice
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
      (wholePrice_nonneg ha'.le hZ (by unfold faceReserve; positivity)
        (by unfold faceReserve; positivity) measureReal_nonneg)))
  obtain ⟨E,hE,hs,hs'⟩ := hFew x
  have hl : μ.real E ≤ ρ :=
    (ENNReal.toReal_mono (measure_ne_top (ν₀) _) ((hμ.trans Measure.restrict_le_self) E)).trans hs
  refine ⟨E,hE,hl,fun _ _ => hclose,?_⟩
  have hper : ∀ᵐ z ∂μ.restrict E, ∃ i,
      ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Y : ℝ),
        h.Follows z v V (pick i) (j+1) → (∀ l ∈ Finset.Icc (pick i) (j+1), ‖V l‖ ≤ Y) →
        Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V (j+1))) x ≤
          A^p*h.tileCost hj (hu i).1 z v V x (heatReserve m) Y := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s:=E)) hbad] with z hz
    have hg : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A := not_not.mp hz
    obtain ⟨i,hi⟩ := hv x.1 x.2 z hg
    refine ⟨i,?_⟩
    intro v V Y hm₁ hm₂
    exact h.tile_bound hj hy (hu i).1 z v V hε hb.le hp hq hk (hu i).2.2
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by omega : f ≠ 0))
        (s.grid.pos _).le).trans (hu i).2.1) hg x hi hm₁ hm₂
  obtain ⟨G,_,hG,hg⟩ := h.tile_envelope hj hy ha hA hw hx hh hU ((Measure.restrict_le_self (s:=E)).trans hμ) pick
    (fun i => (hu i).1) (fun i => (hu i).2.2) hZ hm hO x hper
  rw [Fintype.card_fin] at hG
  have h₁' : Cost (μ.restrict E) G (tilePrice 0 A Z +
      nearLoss (2*n+1) p A * ‖kinetic v.2.1‖ * Real.sqrt (μ.real E)) := by
    rw [← show (μ.restrict E).real univ = μ.real E by rw [Measure.real_def,Measure.restrict_apply_univ]; rfl]
    refine hG.increase ?_ (hr v hZ measureReal_nonneg (he Measure.restrict_le_self))
    unfold gridPrice
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
      (wholePrice_nonneg ha'.le hZ (by unfold faceReserve; positivity)
        (by unfold faceReserve; positivity) measureReal_nonneg)))
  have hq₀ := (ae_restrict_mem (μ:=μ) hE.compl).mono fun z hz => hs' z hz
  obtain ⟨F,hF,hg'⟩ := h.quiet_bound hj hy (hu 0).1 ha hA hw hx hh hU
    (Measure.restrict_le_self.trans hμ) (hu 0).2.2
    ((mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by omega : f ≠ 0))
      (s.grid.pos _).le).trans (hu 0).2.1) hZ (hm 0) (hO 0) x hq hq₀
  have h₂ : Cost (μ.restrict Eᶜ) F (tilePrice 0 A Z) := by
    have hb' := hr₀ hZ measureReal_nonneg (he (Measure.restrict_le_self (s:=Eᶜ)))
    apply hF.increase
    · unfold gridPrice
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
        (wholePrice_nonneg ha'.le hZ (by unfold faceReserve; positivity)
          (by unfold faceReserve; positivity) measureReal_nonneg))
    refine le_trans ?_ hb'
    refine le_mul_of_one_le_left ?_ (by exact_mod_cast show 1 ≤ 2*n+1 by omega)
    unfold gridPrice
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
      (wholePrice_nonneg ha'.le hZ (by unfold faceReserve; positivity)
        (by unfold faceReserve; positivity) measureReal_nonneg))
  exact ⟨⟨F,h₂,hg'⟩,G,h₁',hg⟩

end Room

end Gauge
end Critical.Shield.Method.Vary

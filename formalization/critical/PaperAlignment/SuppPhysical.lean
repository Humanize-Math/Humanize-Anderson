import PaperAlignment.SuppPieces
import PaperAlignment.LiftComplete

/-! Activation estimates for a capped prefix stop at the current cell.
The probability exponent precedes the requested inverse power. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem prefix_events (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ A J : ℝ, ∃ κ > 0, ∀ᶠ n in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = n → AdmissibleRecord W φ q m L B J a →
      ∀ j < a.r.k, withinCap a P (A*a.i.variance) (j+1) →
      m.padding φ a.i a.r 0 ≤ κ*Real.sqrt (a.r.t (j+1)) →
      ∀ (u : Fin (a.r.tiles j).n) (S : Set (Space Ω)), CellBad W φ a j u S →
      BallEvent W p n (Real.sqrt (a.r.t (j+1))*n^(-20:ℝ)) κ c (restore W ⁻¹' S) := by
  have hH : 0 ≤ SmallBall.exponent p c := by unfold SmallBall.exponent; positivity
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [OffBall.clipping W φ hH,eventually_gt_atTop (0:ℝ)] with B hclip hb
  intro q m d hh hδ A J
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hc'⟩ := (uniform_closed W φ m L hl d hb hT).exists
  obtain ⟨J',hA,hJ⟩ := ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J)).exists
  have hA' : A ≤ (rateAt l).height φ β J' := by linarith only [hA]
  obtain ⟨e,he,_⟩ := hc' J'
  obtain ⟨κ,hκ,T,h₀⟩ := he.shield_forbid hl hb d hH hclip hT hh hK hk' hm
  refine ⟨κ,hκ,?_⟩
  have hpow := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)
  filter_upwards [trust_at_prefix W φ m L hl d hh hb hδ hu A J,
    eventually_ge_atTop T,hpow.eventually (gt_mem_nhds hκ)] with n hN hT hpow
  intro a hn ha j hj hcap hp u S hS
  have ht := hN a hn ha (j+1) hj hcap
  have hpre : withinCap a P ((rateAt l).height φ β J' * a.i.variance) (j+1) :=
    fun i hi t h => (hcap i hi t h).trans_le (mul_le_mul_of_nonneg_right hA' a.i.variance_pos.le)
  let v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨a,ha.origin,j,hj,u,fun k hk => (ht k (hk.trans (Nat.lt_succ_self _))).safe⟩
  have ho : ObservedRecord W φ q m L B J' (rateAt l) a j :=
    ⟨mass_mono ha hJ,fun k hk => ht k (hk.trans (Nat.lt_succ_self _)),hpre⟩
  have hR : Real.sqrt (a.r.t (j+1))*n^(-20:ℝ) ≤ κ*Real.sqrt (a.r.t (j+1)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hpow.le (Real.sqrt_nonneg _)
  constructor
  · obtain ⟨U,hu,hU⟩ := hS.1
    rw [hU]
    exact (hu.preimage (m.data_measurable _ _ _ _ _)).preimage (restore_measurable _)
  intro x
  have h₁ := raw_separate W φ v x hκ hp hR
  have hv := h₁.threshold ho.2.1 (fun X => h₀ v X (hT.trans_eq hn.symm) ho) hS.1 hS.2
  have hh : v.p.i.length = n := hn
  dsimp only at hv
  rw [hh] at hv
  exact hv

/-- At each prefix face the same result holds on any polynomial union
of bad cells at that scale. The moment order need not be a power of two. -/
theorem paper_supp_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ A J : ℝ, ∃ κ > 0, ∀ D v o : ℕ, ∀ᶠ n in atTop,
      ∀ a : Course (Space Ω) m, a.i.length = n → AdmissibleRecord W φ q m L B J a →
      ∀ j < a.r.k, withinCap a P (A*a.i.variance) (j+1) →
      m.padding φ a.i a.r 0 ≤ κ*Real.sqrt (a.r.t (j+1)) →
      ∀ {H : ℝ} {Z : (ℕ → Ω) → ℂ}, 0 ≤ H → Measurable Z →
      LocalPieces W p D v o n (Real.sqrt (a.r.t (j+1))*n^(-20:ℝ)) c H Z →
      ∀ {ι : Type} (I : Finset ι) (S : ι → Set (Space Ω)), (I.card:ℝ) ≤ n^o →
      (∀ i ∈ I, ∃ u, CellBad W φ a j u (S i)) →
      Bound ν₀ p ((⋃ i ∈ I, restore W ⁻¹' S i).indicator Z) ((n^v)⁻¹*H) := by
  filter_upwards [prefix_events W φ L hl hu p hc] with B he
  intro q m d hh hδ A J
  obtain ⟨κ,hκ,h⟩ := he q m d hh hδ A J
  refine ⟨κ,hκ,?_⟩
  intro D v o
  filter_upwards [h,polynomial_union W hp hκ D v o] with n hn hpoly
  intro a ha hr j hj hcap hpad H Z hH hZ hl ι I S hI he
  refine hpoly hH hZ hl I (fun i => restore W ⁻¹' S i) hI ?_
  intro i hi
  obtain ⟨u,hS⟩ := he i hi
  exact hn a ha hr j hj hcap hpad u (S i) hS

#print axioms paper_supp_cells
end Critical.Shield.Method

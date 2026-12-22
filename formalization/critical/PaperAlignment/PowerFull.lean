import PaperAlignment.PowerConvex
import PaperAlignment.PowerAge
import PaperAlignment.PowerFlags
import PaperAlignment.PowerBudget
import PaperAlignment.PowerPrice
import PaperAlignment.PowerChannels


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenFullProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
open Moment
variable (eP : ℕ) {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep
theorem any_layerEven (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) {D : ℝ} (hD : 0 < D) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      Real.exp t ≤ 1 → Real.exp (-3*M) ≤ quarterTime t i → (ageEven eP M) < i →
      ModerateVisits W₀ φ a o M (stepRadius t i) (gate16 M D σ) j σ →
      ModerateVisits W₀ φ a o M (stepRadius t i) (gate16 M D (capEven eP)) j (capEven eP) →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-10*(Z*M)) ∧ ∀ z ∉ E,
      let p := pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D (capEven eP)) ξ z
      ∃ Q : UnitTorus → ℝ, Integrable Q ν ∧
        (∀ x, 0 ≤ Q x ∧ (priceFactor o q ξ*gate16 M D σ < p i x → p i x ^(order eP) ≤ Q x)) ∧
        ∀ y, (∫ x, Q x * window (slope o t (i-(ageEven eP M))) x y) ≤
          M^(-(eP+2:ℝ)-σ/2) * (stepRadius t (i-(ageEven eP M)))^4 := by
  obtain ⟨G₁,hG,hg⟩ := window_L1 o.hi
  filter_upwards [eventually_ge_atTop (512:ℝ),exp_dominate_even eP (Z+1),
    budgetEven eP hσ hσ' hG hD (priceFactor o q ξ) o.ξ] with M hm hx hk
  intro a t i j ht hl hi hv hw
  obtain ⟨h₀,hv⟩ := hv
  let s := stepRadius t i
  let r := stepRadius t (i-(ageEven eP M))
  have hs : 0 < s := step_pos t i
  have hr : 0 < r := step_pos t _
  have hM : 0 < M := by linarith
  obtain ⟨_,hs',hu⟩ := age hl ht
  obtain ⟨hn,hs₀,hb,_,hc⟩ := cover_bounds hm hs hu hs'
  obtain ⟨hsr,hr'⟩ := ratio_large_even eP (by linarith : 1 ≤ M) hi t
  obtain ⟨f,hf,hf'⟩ := partition_cells hn
  have hu' (x : UnitTorus) := (hf' x).trans hs₀
  choose E h₁ h₂ h₃ using fun i => hv (unitScreeningGridCentre (cells s) i)
  obtain ⟨c,hc'⟩ := grid_flags hn E h₁ h₀ hb
  obtain ⟨R,hR,hp,h⟩ := weighted_everywhere hf hs hu' o.hi hsr E
    (fun i => reads_measurable (h₁ i)) h₂ (by positivity) c hc'
    (by positivity : 0 ≤ M^(eP+60)) (ratio_fourth_even eP hm hs hr') (1/M^(eP+50)) (hg hr)

  obtain ⟨h₀',hw⟩ := hw
  choose F h₁' h₂' h₃' using fun i => hw (unitScreeningGridCentre (cells s) i)
  obtain ⟨c',hc''⟩ := grid_flags hn F h₁' h₀' hb
  obtain ⟨R',hR',hp',h'⟩ := weighted_everywhere hf hs hu' o.hi hsr F
    (fun i => reads_measurable (h₁' i)) h₂' (by positivity) c' hc''
    (by positivity : 0 ≤ M^(eP+60)) (ratio_fourth_even eP hm hs hr') (1/M^(eP+50)) (hg hr)
  refine ⟨R ∪ R',hR.union hR',(measureReal_union_le R R').trans
    ((add_le_add (hp.trans (hx hs hu hs')) (hp'.trans (hx hs hu hs'))).trans
      (price_union16 (by linarith) Z)),fun z hz => ?_⟩
  have hd : 0 < gate16 M D σ := by
    have := Real.log_pos (by linarith : 1 < M)
    unfold gate16
    positivity
  exact ⟨_,price_estimateEven eP (t := t) (i := i) hf hd (fun x he => h₃ (f x) z he x (hu' x))
    (fun x he => h₃' (f x) z he x (hu' x)) (h z (fun he => hz (.inl he)))
    (h' z (fun he => hz (.inr he))) (hk hc)⟩


def ConcentratedEven (Z : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : ℝ, ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-9*(Z.val*M)) ∧ ∀ z ∉ E,
      ∀ n : ℕ, (∀ l ≤ n, a.τ ≤ stage t l) →
        PricesEven eP o t n (ageEven eP M)
          (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D (capEven eP)) ξ z)
          (priceFactor o q ξ*gate16 M D σ) (M^(-(eP+2:ℝ)-σ/2))

theorem ModerateEven.concentrated (h : ModerateEven eP W₀ φ m L B J K) (Z : Depth) :
    ConcentratedEven eP Z W₀ φ m L B J K := by
  obtain ⟨γ,hγ,hh⟩ := h
  refine ⟨γ,hγ,?_⟩
  intro o ho
  obtain ⟨D,hD,hv⟩ := hh o ho
  refine ⟨D,hD,?_⟩
  intro ξ σ hσ hl
  filter_upwards [hv hσ (by unfold capEven;linarith only [hl,Nat.cast_nonneg (α:=ℝ) eP]),hv (capEven_pos eP) le_rfl,
    any_layerEven eP W₀ φ m o hσ hl hD Z.val ξ, eventually_ge_atTop (512:ℝ)] with M hv hw hb hm
  intro a j t hM ha hf hp hn
  have ht : Real.exp t ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩
  have hτ : Real.exp (-3*M) ≤ a.τ := hM ▸ record_micro ha
  let k := (ageEven eP M)
  let I := {i : Fin (⌈3*M⌉₊+1) // k < i.val ∧ a.τ ≤ quarterTime t i.val}
  classical
  choose E he hE hQ using fun i : I => hb ht (hτ.trans i.2.2) i.2.1
    (hv hM ha hf hp hn i.1 i.2.2) (hw hM ha hf hp hn i.1 i.2.2)
  refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_,?_⟩
  · have hc : (Fintype.card I:ℝ) ≤ (⌈3*M⌉₊:ℝ)+1 := by
      exact_mod_cast (Fintype.card_le_of_injective Subtype.val
        (Subtype.val_injective : Function.Injective (fun i : I => i.val))).trans_eq
          (Fintype.card_fin _)
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hE i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (layer_sum Z hm)
  intro z hz n hτ' i hi hi'
  have hu : a.τ ≤ quarterTime t i := hτ' (i+1) hi
  have hu' : i ≤ ⌈3*M⌉₊ := by
    exact_mod_cast (age (hτ.trans hu) ht).1.trans (Nat.le_ceil _)
  let u : I := ⟨⟨i,Nat.lt_succ_of_le hu'⟩,hi',hu⟩
  exact hQ u z (fun he => hz (mem_iUnion.mpr ⟨u,he⟩))

end Critical.Shield.Spatial.Quartic



import Critical.AnnulusPowerSolved
import PaperAlignment.ShapeDriftScarce
import PaperAlignment.ShapeMovedModeratePoints
import PaperAlignment.ShapeMovedJointInputs
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedSixteen_moderatePriceEventsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedSixteen_moderatePriceEventsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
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

theorem shape_any_layer16 (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) {D : ℝ} (hD : 0 < D) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {φ : UnitTorusMollifier} {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      Real.exp t ≤ 1 → Real.exp (-3*M) ≤ quarterTime t i → ⌈100*Real.log M⌉₊ < i →
      ModerateVisits W₀ φ a o M (stepRadius t i) (gate16 M D σ) j σ →
      ModerateVisits W₀ φ a o M (stepRadius t i) (gate16 M D 10) j 10 →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-10*(Z*M)) ∧ ∀ z ∉ E,
      let p := pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D 10) ξ z
      ∃ Q : UnitTorus → ℝ, Integrable Q ν ∧
        (∀ x, 0 ≤ Q x ∧ (priceFactor o q ξ*gate16 M D σ < p i x → p i x ^16 ≤ Q x)) ∧
        ∀ y, (∫ x, Q x * window (slope o t (i-⌈100*Real.log M⌉₊)) x y) ≤
          M^(-8-σ/2) * (stepRadius t (i-⌈100*Real.log M⌉₊))^4 := by
  obtain ⟨G₁,hG,hg⟩ := window_L1 o.hi
  filter_upwards [eventually_ge_atTop (512:ℝ),exp_dominate (Z+1),
    budget16 hσ hσ' hG hD (priceFactor o q ξ) o.ξ] with M hm hx hk
  intro φ a t i j ht hl hi hv hw
  obtain ⟨h₀,hv⟩ := hv
  let s := stepRadius t i
  let r := stepRadius t (i-⌈100*Real.log M⌉₊)
  have hs : 0 < s := step_pos t i
  have hr : 0 < r := step_pos t _
  have hM : 0 < M := by linarith
  obtain ⟨_,hs',hu⟩ := age hl ht
  obtain ⟨hn,hs₀,hb,_,hc⟩ := cover_bounds hm hs hu hs'
  obtain ⟨hsr,hr'⟩ := ratio_large (by linarith : 1 ≤ M) hi t
  obtain ⟨f,hf,hf'⟩ := partition_cells hn
  have hu' (x : UnitTorus) := (hf' x).trans hs₀
  choose E h₁ h₂ h₃ using fun i => hv (unitScreeningGridCentre (cells s) i)
  obtain ⟨c,hc'⟩ := grid_flags hn E h₁ h₀ hb
  obtain ⟨R,hR,hp,h⟩ := weighted_everywhere hf hs hu' o.hi hsr E
    (fun i => reads_measurable (h₁ i)) h₂ (by positivity) c hc'
    (by positivity : 0 ≤ M^60) (ratio_fourth hm hs hr') (1/M^50) (hg hr)

  obtain ⟨h₀',hw⟩ := hw
  choose F h₁' h₂' h₃' using fun i => hw (unitScreeningGridCentre (cells s) i)
  obtain ⟨c',hc''⟩ := grid_flags hn F h₁' h₀' hb
  obtain ⟨R',hR',hp',h'⟩ := weighted_everywhere hf hs hu' o.hi hsr F
    (fun i => reads_measurable (h₁' i)) h₂' (by positivity) c' hc''
    (by positivity : 0 ≤ M^60) (ratio_fourth hm hs hr') (1/M^50) (hg hr)
  refine ⟨R ∪ R',hR.union hR',(measureReal_union_le R R').trans
    ((add_le_add (hp.trans (hx hs hu hs')) (hp'.trans (hx hs hu hs'))).trans
      (price_union16 (by linarith) Z)),fun z hz => ?_⟩
  have hd : 0 < gate16 M D σ := by
    have := Real.log_pos (by linarith : 1 < M)
    unfold gate16
    positivity
  exact ⟨_,price_estimate16 (t := t) (i := i) hf hd (fun x he => h₃ (f x) z he x (hu' x))
    (fun x he => h₃' (f x) z he x (hu' x)) (h z (fun he => hz (.inl he)))
    (h' z (fun he => hz (.inr he))) (hk hc)⟩

end Critical.Shield.Spatial.Quartic

end

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedSixteen_moderatePriceFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedSixteen_moderatePriceFullProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep

def SegmentConcentrated16 (Z : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : ℝ, ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-9*(Z.val*M)) ∧ ∀ z ∉ E,
      ∀ n : ℕ, (∀ l ≤ n, a.τ ≤ stage t l) →
        Prices16 o t n ⌈100*Real.log M⌉₊
          (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D 10) ξ z)
          (priceFactor o q ξ*gate16 M D σ) (M^(-8-σ/2))

theorem SegmentModerateFlags.concentrated16 (h : SegmentModerateFlags W₀ φ ψ m L B J K) (Z : Depth) :
    SegmentConcentrated16 Z W₀ φ ψ m L B J K := by
  obtain ⟨γ,hγ,hh⟩ := h
  refine ⟨γ,hγ,?_⟩
  intro o ho
  obtain ⟨D,hD,hv⟩ := hh o ho
  refine ⟨D,hD,?_⟩
  intro ξ σ hσ hl
  filter_upwards [hv hσ (by linarith),hv (by norm_num : (0:ℝ) < 10) le_rfl,
    shape_any_layer16 W₀ m o hσ hl hD Z.val ξ, eventually_ge_atTop (512:ℝ)] with M hv hw hb hm
  intro tₛ htₛ a j t hM ha hf hp hn
  have ht : Real.exp t ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩
  have hτ : Real.exp (-3*M) ≤ a.τ := hM ▸ record_micro ha
  let k := ⌈100*Real.log M⌉₊
  let I := {i : Fin (⌈3*M⌉₊+1) // k < i.val ∧ a.τ ≤ quarterTime t i.val}
  classical
  choose E he hE hQ using fun i : I => hb ht (hτ.trans i.2.2) i.2.1
    (hv htₛ hM ha hf hp hn i.1 i.2.2) (hw htₛ hM ha hf hp hn i.1 i.2.2)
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

end

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedSixteen_annulusPowerSolvedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedSixteen_annulusPowerSolvedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic
variable {σ D : ℝ}


def SegmentSixteen (ζ₀ : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {C χ : ℝ}, 0 < C → 0 < χ →
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧ ∀ z ∉ E,
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
        IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
        ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
          Mass16 (R f) (M^χ * Real.exp t^4)

theorem segment_solved16 (hr : SegmentScarceAt (bump ζ₀) W₀ φ ψ m L B J K)
    (hp : Quartic.SegmentModerateFlags W₀ φ ψ m L B J K) :
    SegmentSixteen ζ₀ W₀ φ ψ m L B J K := by
  intro C χ _hC hχ
  obtain ⟨γ,hγ,hh⟩ := hr
  obtain ⟨γ₁,hγ₁,he⟩ := hp.concentrated16 ζ₀
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta (lt_min hγ hγ₁)
  obtain ⟨D,hD,hd⟩ := he o (ho.trans (min_le_right _ _))
  obtain ⟨σ,b,hσ,hσ',hb,hx⟩ := course16 W₀ o q (2*C) q.setup.potential 0 hD hχ
  obtain ⟨p⟩ := Flexible.threshold o q 0 hb
  obtain ⟨H,hrare⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ (ho.trans (min_le_left _ _)) p.positive p.unit p.large
  filter_upwards [hrare,hd 0 hσ hσ',hx (H*priceFactor o q 0),face_large q.beta,
    eventually_ge_atTop (2:ℝ)] with M hr₀ hd₀ hx₀ ht hm
  intro tₛ htₛ a j t hM ha hf hp' hn
  subst M
  obtain ⟨G,hG,ch⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hpE,hg⟩ := critical_growth ch p hb (hr₀ htₛ rfl ha hf hp' hn)
  obtain ⟨F,hF,hpF,hf'⟩ := hd₀ htₛ rfl ha hf hp' hn
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hpE (hpF.trans (le_add_of_nonneg_right (Real.exp_pos _).le))).trans
      (three_cost ζ₀ hm)),?_⟩
  intro z hz G' hG' R hR f hu hf₁
  obtain ⟨hu₁,hu₂⟩ := solved_cost hG' R hR f hu hf₁
  exact hx₀ ch rfl (record_micro ha) (face_ceiling ha hf) (bare_of_origin ha.origin z)
    ⟨R f,hR.inDomain f⟩ hu₁ hu₂ (hg z (fun he => hz (.inl he)) _) (hf' z (fun he => hz (.inr he)))

end Critical.Shield.Spatial.Deep

end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance movedSixteen_segFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

namespace MeanPath


theorem segment_tailed16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J κ : ℝ, 
      ∃ e : TailRange, SegmentPeelControl W φ χ q m L B J κ (rateAt l) e ∧ e.z ≤ 1 := by
  obtain ⟨D,_,h⟩ := segment_uniform_pair_step W φ χ m L b.profiles b.moving hb
    (segment_mass W φ χ m L B b.profiles b.moving)
  filter_upwards [eventually_ge_atTop D] with l hD

  intro J κ
  obtain ⟨c,hc,he⟩ := PointCut.segment_complete_from W φ χ m L B J κ (rateAt l)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.segment_small_from W φ χ m L B J κ e b.profiles b.moving hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.segment_control_from (segment_first W φ χ m L J κ _ b.profiles b.moving hb hu)
    hp (h J κ _ e (hD.trans (le_max_right _ _)) hu)
  exact ⟨e,ht,hu⟩

end MeanPath

end Critical.Shield.Method

end

import PaperAlignment.PowerArrival
import PaperAlignment.PowerRecourse

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenCourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem courseEven (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (o : Optic (Space Ω) β) (q : Plan β) (C K ξ : ℝ)
    {D χ : ℝ} (hD : 0 < D) (hχ : 0 < χ) :
    ∃ σ b : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < b ∧ ∀ H : ℝ,
      ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j : ℕ} {t : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ → t ≤ -(β/2)*M →
      Bare a z K → ∀ v : UnitTorusDomain, ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        Growth (bare o hG v t) (extra o a j t z v) n b H) →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        PricesEven eP o t n (ageEven eP M)
          (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D (capEven eP)) ξ z)
          (priceFactor o q ξ*gate16 M D σ) (M^(-(eP+2:ℝ)-σ/2))) →
      MassPower v.val (order eP) (M^χ * Real.exp t^4) := by
  obtain ⟨σ,b,hσ,hσ',hb,h⟩ := recurseEven eP o q C ξ W₀ hD (half_pos hχ)
  refine ⟨σ,b,hσ,hσ',hb,fun H => ?_⟩
  filter_upwards [h H,arrivalEven eP (W₀:=W₀) o q C K hχ,leak_rate q] with M hm hx hl
  intro m a j t G hG z ha hM hτ ht hu v hv hv' hg hp
  obtain ⟨k,hk,h₁,h₂⟩ := final_index hτ ha.bottom
    (by linarith only [ha.small.unit,ha.pos])
  have hw := width_pos t k
  have hs : width t k ^ 2 ≤ 64*a.τ := by
    refine (pow_le_pow_left₀ hw.le h₂ 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hτ)]
    norm_num
  have hL : ticks a = (⌊M⌋₊:ℝ) := by rw [ticks,hM]
  rw [←hL] at hl
  exact hx ha v hu hl.1 hv hv' (h₁ k le_rfl) hs
    (hm ha v hl.1 hl.2.2 hl.2.1 hv hv' h₁ ht hk (hp k h₁) (hg k h₁))

end Critical.Shield.Spatial.Quartic


namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance powerSolvedEvenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance powerSolvedEvenProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic Quartic.Moment
variable (eP : ℕ)
variable {σ D : ℝ}


def AllEven (ζ₀ : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {C χ : ℝ}, 0 < C → 0 < χ →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧ ∀ z ∉ E,
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
        IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
        ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
          MassPower (R f) (order eP) (M^χ * Real.exp t^4)

theorem solvedEven (hr : ScarceAt (bump ζ₀) W₀ φ m L B J K)
    (hp : Quartic.ModerateEven eP W₀ φ m L B J K) :
    AllEven eP ζ₀ W₀ φ m L B J K := by
  intro C χ _hC hχ
  obtain ⟨γ,hγ,hh⟩ := hr
  obtain ⟨γ₁,hγ₁,he⟩ := hp.concentrated eP ζ₀
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta (lt_min hγ hγ₁)
  obtain ⟨D,hD,hd⟩ := he o (ho.trans (min_le_right _ _))
  obtain ⟨σ,b,hσ,hσ',hb,hx⟩ := courseEven eP W₀ o q (2*C) q.setup.potential 0 hD hχ
  obtain ⟨p⟩ := Flexible.threshold o q 0 hb
  obtain ⟨H,hrare⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ (ho.trans (min_le_left _ _)) p.positive p.unit p.large
  filter_upwards [hrare,hd 0 hσ hσ',hx (H*priceFactor o q 0),face_large q.beta,
    eventually_ge_atTop (2:ℝ)] with M hr₀ hd₀ hx₀ ht hm
  intro a j t hM ha hf hp' hn
  subst M
  obtain ⟨G,hG,ch⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hpE,hg⟩ := critical_growth ch p hb (hr₀ rfl ha hf hp' hn)
  obtain ⟨F,hF,hpF,hf'⟩ := hd₀ rfl ha hf hp' hn
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hpE (hpF.trans (le_add_of_nonneg_right (Real.exp_pos _).le))).trans
      (three_cost ζ₀ hm)),?_⟩
  intro z hz G' hG' R hR f hu hf₁
  obtain ⟨hu₁,hu₂⟩ := solved_cost hG' R hR f hu hf₁
  exact hx₀ ch rfl (record_micro ha) (face_ceiling ha hf) (bare_of_origin ha.origin z)
    ⟨R f,hR.inDomain f⟩ hu₁ hu₂ (hg z (fun he => hz (.inl he)) _) (hf' z (fun he => hz (.inr he)))

end Critical.Shield.Spatial.Deep



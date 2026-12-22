import Critical.SpatialRestartFourthFit
import Critical.AnnulusPowerCourse


noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance annulusPowerSolvedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annulusPowerSolvedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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



open Quartic
variable {σ D : ℝ}


def Sixteen (ζ₀ : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
          Mass16 (R f) (M^χ * Real.exp t^4)

theorem solved16 (hr : ScarceAt (bump ζ₀) W₀ φ m L B J K)
    (hp : Quartic.ModerateFlags W₀ φ m L B J K) :
    Sixteen ζ₀ W₀ φ m L B J K := by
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

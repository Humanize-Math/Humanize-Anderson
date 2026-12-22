import Critical.JointHighTest

/-! Regularity is a consequence of the uniform dyadic mass bound and
the distributional equation. No heat regularity of the limiting
resolvent needs to be assumed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Point.High Set
variable {K t V : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}
    {R : Point.High.Inverse} {h : EuclideanRealL2}

namespace Look

private theorem distribution (he : Tested R h) (f : RareWeakPDETest) :
    let u := R f.asLp
    let F := f.asLp - Point.High.correction u
    hasWeakNegativeLaplacian4 u (fun x => F x + h x*u x) := by
  intro u F
  let Z : ℕ → Coordinates 4 → ℝ := 0
  have hi : ∀ i, Integrable (fun x => Z i x * u x) := by simp [Z]
  have hs : Summable (fun i => ∫ x, ‖Z i x * u x‖) := by
    simpa only [Z,Pi.zero_apply,zero_mul,norm_zero,integral_zero] using
      (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  have hz (k : RareWeakPDETest) :
      ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,Point.High.correction u⟫_ℝ -
        (∫ x, h x*k.value x*u x) + (∑' i, (1:ℝ)*(∫ x,k.value x*Z i x*u x)) =
          ⟪k.asLp,f.asLp⟫_ℝ := by
    simpa only [Z,Pi.zero_apply,mul_zero,zero_mul,integral_zero,tsum_zero,add_zero] using he f k
  have hw := hasWeakNegativeLaplacian4_of_marked_limit_tests u f.asLp
    Point.High.correction h (Lp.memLp h) Z 1 hi hs hz
  intro k
  rw [hw k]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f.asLp (Point.High.correction u)] with x hx
  unfold F
  rw [hx,Pi.sub_apply]
  simp [Z,rareSummedAddedPotential]

theorem Limits.equation (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hp : Products v ω h R) : Equation h R := by
  have he := hl.tested hv hN hp
  refine ⟨hl.symmetric hv,?_,he⟩
  intro f
  obtain ⟨r,C,hr,hu,hC,hc⟩ := hl.morrey hv hN f.asLp
  exact Morrey.regular (u := R f.asLp) (F := f.asLp - Point.High.correction (R f.asLp))
    (H := fun x => h x * R f.asLp x) ((Lp.memLp h).integrable_mul (Lp.memLp _))
    (distribution he f) hr hu hC hc

end Look

def ProductProfiles (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (V : ℝ) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) V (e.c*t^2),
        ∀ θ ω h, Selected s θ ω h → ‖h‖ ≤ 1/2*Real.sqrt sobolevSq →
          ∀ R, Look.Limits (v ∘ ρ ∘ θ) ω R → Look.Products (v ∘ ρ ∘ θ) ω h R

theorem ProductProfiles.physical (h : ProductProfiles W φ m L B J rates e V) :
    PhysicalProfiles W φ m L B J rates e V := by
  intro K t v hK ht hN hz hv
  obtain ⟨ρ,hρ,s,hs⟩ := h K t v hK ht hN hz hv
  refine ⟨ρ,hρ,s,?_⟩
  intro θ ω f hθ hf R hl
  exact hl.equation (fun n => hv _) (hN.comp (hρ.comp hθ.mono).tendsto_atTop)
    (hs _ _ _ hθ hf R hl)

end PointCut
end Critical.Shield.Method

import PaperAlignment.AnchorPrepared

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance anchorJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

open Prescribed RealAxis

variable {β : ℝ} {q : Seed.Plan β} {m : Method q.setup}

theorem T_anchor_screen :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧ ∀ᶠ B in atTop, ∀ (q : Seed.Plan β) (m : Method q.setup),
      ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, ⌊i.length⌋₊ = n →
      ∀ Gₐ : KineticMatrix, ∀ hₐ : matrixCube Gₐ (1/128),
      let x := i.y*Real.sqrt Gₐ.det/i.length - 1
      |x| ≤ 2*β/1000 →
      ∀ G : KineticMatrix, (∀ a b, G a b = G b a) →
      ∀ (hG : matrixCube G (1/16)), (∀ j k, |G j k - Gₐ j k| ≤ ((n:ℝ)^4)⁻¹) →
      let h := enlarge hG (show (1:ℝ)/16 ≤ 1/8 by norm_num)
      ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c G h z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c G h z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
        |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        |c| ≤ 2*Real.exp (2*i.length) ∧
        ∃ v : Prescribed.Prepared W φ m B i,
        Nonempty (Mesh q.setup i.length (micro (2+1) B i)) ∧
        ∀ r : Mesh q.setup i.length (micro (2+1) B i),
          let g := enlarge hG (show (1:ℝ)/16 ≤ 1/8 by norm_num)
          let a := enlarge hₐ (show (1:ℝ)/128 ≤ 1/8 by norm_num)
          let p := Prescribed.physical W φ m (2+1) B i.length i c x g a v.start.good.2.1.1 r
          Regular p ∧ p.a = matrixHeat Gₐ a ∧
          (∀ j, (p.pre j).ref.D = (matrixKinetic G g).D) ∧
          (∀ j z₀, PreservesReal ((p.pre j).V z₀)) ∧
          (∀ z₀ j, j ≤ r.k → ‖((p.pre j).V z₀)‖ ≤ q.setup.potential/micro (2+1) B i) ∧
          (∀ z₀ j, j ≤ r.k → ∀ t, r.t j ≤ t → t ≤ (1+10*q.setup.δ/2)*r.t j →
            Screen.Lower (matrixHeat Gₐ a) (Screen.form ((p.pre j).A z₀)) t (10*q.setup.δ) ∧
            Screen.Lower (matrixHeat G g) (Screen.form ((p.pre j).A z₀)) t (10*q.setup.δ)) ∧
          ∀ z₀ j, j < r.k → ∀ (u : Fin (r.tiles j).n) k, k ≤ j →
            ∃ e : Earlier ((p.site j u).window z₀) (10*q.setup.δ),
              e.s = r.t (k+1) ∧ e.A = (p.pre k).A z₀ := by
  obtain ⟨C,hC,h⟩ := T_anchor_mass W φ
  refine ⟨C,hC,?_⟩
  filter_upwards [Prescribed.prepare (β:=β) W φ] with B hB q m F hs δ hδ
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hB q m)
  filter_upwards [h F hs δ hδ,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop S)]
    with n hn h₀ i hi Gₐ hₐ x hx G hsym hG hnear g c
  subst n
  have ht := Nat.floor_le i.length_pos.le
  have hu : |x| ≤ 1/4 := hx.trans (by linarith only [q.short])
  obtain ⟨he,hf⟩ := hn i ⟨ht,(Nat.lt_floor_add_one i.length).le⟩ Gₐ hₐ hu G hsym g c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hl,hm⟩ := hf R hR hd
  have hc := reference_corridor hₐ hu
  have v := hS i.length (h₀.trans ht) i rfl hc
  exact ⟨hl,hm,v,v.joint hG hₐ hsym hc hm hnear hx⟩

end Critical.Shield.Method

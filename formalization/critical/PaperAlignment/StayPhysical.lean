import PaperAlignment.StaySurvey
import PaperAlignment.StayRadii
import PaperAlignment.StayBox

/-! T:stay. The physical resolvent is at d = 1, as specified directly
before T:lift. First localize at arbitrary mass, then check every radius
and both faces of each insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]

def matrixHamiltonian (i : Cutoff) (c : ℝ) (G : KineticMatrix) (hG : matrixCube G (1/8))
    (z : Ω) : Hamiltonian :=
  (matrixKinetic G hG).D +
    (fixedMassPerturbation i.strength i.ε (c-1) (φ.sample W i.ε z)).toLinearMap.comp
      UnitTorusDomain.subtype

/-- Only the matrix and scalar working ranges are imposed on the input.
The existence of a physical inverse is included. The estimate holds for
every version of that inverse. -/
theorem T_stay_matrix (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup) (Cₘ A₁ : ℝ), 0 < Cₘ ∧ 0 < A₁ ∧
      ∀ F : C(UnitTorus, ℝ), ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ G : KineticMatrix, (∀ a b, G a b = G b a) →
      matrixCube G (1/Real.sqrt i.length) →
      |i.y*Real.sqrt G.det/i.length - 1| ≤ 2*β/1000 →
      ∃ hG : matrixCube G (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
      |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        m.PhysicalCap W φ q B A₁ i c hG := by
  filter_upwards [T_stay_recorded W φ β hβ hu,eventually_gt_atTop (0:ℝ)] with B hh hb
  obtain ⟨q,m,A,hA,h⟩ := hh
  refine ⟨q,m,2*(Outer.threshold φ+1),100*A,by linarith [Outer.threshold_nonneg φ],
    by positivity,?_⟩
  intro F hs δ hδ
  have hf := StayProbe.of_C16 hs (Outer.testVector_ae F)
  obtain ⟨N,hn⟩ := eventually_atTop.mp
    ((h hf hδ).and ((Outer.recorded_localization_three φ W hf hδ).and
      ((Outer.fixed_mass_box φ).and ((eventually_ge_atTop (16384:ℝ)).and
        (eventually_ge_atTop (8*((2+1)+B+1)+2))))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn'
  intro i hi G hsym hcube hx
  obtain ⟨hrec,hm,hbox,hl,hmesh⟩ := hn i.length (hn'.trans hi.1)
  obtain ⟨hG,hcorr⟩ := Outer.matrix_corridor hl hcube (hx.trans (by linarith only [hu]))
  refine ⟨hG,?_⟩
  intro c
  let p := Outer.unrestrictedPoint i c G hsym hG hcorr
  refine ⟨⟨RecordContour.original p φ W,p.original_inverse φ W⟩,?_⟩
  intro R hR hd
  have eq (L : ℝ) (hL : |c| ≤ L*Real.exp (2*i.length)) :
      let y : Record.Point i.length L := ⟨i,c,G,hsym,fun a b _ => hG a b,hcorr,hL⟩
      M P (realEntry (RecordContour.original y φ W) (Outer.testVector F)) =
        M P (realEntry R (Outer.testVector F)) := by
    intro y
    apply integral_congr_ae
    filter_upwards [y.original_inverse φ W,hR] with z hr hi'
    have he : RecordContour.original y φ W z = R z := hr.unique hi'
    rw [realEntry,he,realEntry]
  have hD : δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) (Outer.testVector F)) := by
    rw [show M P (realEntry (RecordContour.original p φ W) (Outer.testVector F)) =
      M P (realEntry R (Outer.testVector F)) from eq _ p.mass]
    exact hd
  have hmass := hm p hD
  have hfix := hbox i hcorr c hmass
  let y : Record.Point i.length 2 := ⟨i,c,G,hsym,fun a b _ => hG a b,hcorr,hfix⟩
  have hDy : δ ≤ 1 - M P (realEntry (RecordContour.original y φ W) (Outer.testVector F)) := by
    rw [show M P (realEntry (RecordContour.original y φ W) (Outer.testVector F)) =
      M P (realEntry R (Outer.testVector F)) from eq 2 hfix]
    exact hd
  refine ⟨hmass.trans_eq ?_,physical_cap W φ q m hb i c G hG hsym hcorr hfix hmesh
    (hrec y hx hcube hDy).2⟩
  change (Outer.threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 = _
  rw [inv_pow,div_eq_mul_inv]
  ring

/-- The scalar setting in the paper, with the original physical inverse. -/
theorem T_stay (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup) (Cₘ A₁ : ℝ), 0 < Cₘ ∧ 0 < A₁ ∧
      ∀ F : C(UnitTorus, ℝ), ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ x₀ : ℝ, x₀ ≤ β/1000 →
      |((2*Real.pi^2)⁻¹*i.length*(coupling i.strength i.ε)^2)⁻¹-1| ≤ x₀ →
      ∀ c : ℝ, δ ≤ 1 - M P (realEntry (inverse φ W i c) (Outer.testVector F)) →
      |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        m.PhysicalCap W φ q B A₁ i c (G:=1) (by intro a b; norm_num) := by
  filter_upwards [T_stay_matrix W φ β hβ hu] with B h
  obtain ⟨q,m,Cₘ,A₁,hC,hA,h⟩ := h
  refine ⟨q,m,Cₘ,A₁,hC,hA,?_⟩
  intro F hs δ hδ
  filter_upwards [h F hs δ hδ] with n hn
  intro i hi x₀ hx hxi c hd
  rw [Outer.x_scalar] at hxi
  have sym : ∀ a b, (1:KineticMatrix) a b = (1:KineticMatrix) b a := by
    intro a b
    simp only [Matrix.one_apply,eq_comm]
  obtain ⟨hG,hh⟩ := hn i hi 1 sym (by intro a b; rw [sub_self,abs_zero]; positivity)
    (hxi.trans (by linarith only [hx,hβ]))
  apply (hh c).2 (inverse φ W i c) _ hd
  have he : (matrixKinetic 1 hG).D = bareDomainOperator 1 := Seed.free_eq
  have ho (z : Ω) : matrixHamiltonian W φ i c 1 hG z =
      fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε z) := by
    ext u : 1
    rw [matrixHamiltonian,he,LinearMap.add_apply,fixedMassOperator_eq_bare_add_bounded]
    rfl
  exact (inverse_valid φ W i c).mono fun z hz => by rw [ho]; exact hz

end Critical.Shield.Method


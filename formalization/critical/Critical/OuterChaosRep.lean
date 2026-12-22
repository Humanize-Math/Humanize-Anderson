import Critical.OuterChaosBase
import Critical.OuterChaosScalar
import FixedMass.PhysicalInverseGaussian

/-! Resolve each finite Gaussian polynomial along a single real direction.
The remaining coordinates are orthogonal tests and may be correlated. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Chaos
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (v : RealTorusL2)

private theorem projection (f : RealTorusL2) :
    ∃ (u : RealTorusL2) (r : ℝ), ⟪u,v⟫_ℝ = 0 ∧
      W.evaluate f =ᵐ[(P : Measure Ω)] fun x => W.evaluate u x + r * W.evaluate v x := by
  let r := ⟪f,v⟫_ℝ / ⟪v,v⟫_ℝ
  let u := f - r • v
  refine ⟨u,r,?_,?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    have hn : ⟪v,v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    rw [show u = f - r • v from rfl,inner_sub_left,real_inner_smul_left,
      show r = ⟪f,v⟫_ℝ / ⟪v,v⟫_ℝ from rfl,div_mul_cancel₀ _ hn,sub_self]
  · have hh := whiteNoise_ae_evaluate_add W u (r • v)
    rw [show u + r • v = f by unfold u; abel] at hh
    filter_upwards [hh,whiteNoise_ae_evaluate_real_smul W r v] with x hx hr
    rw [hr]
    exact hx.symm

def Represented (Y : Ω → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → RealTorusL2) (F : (I → ℝ) × ℝ → ℂ),
    (∀ i, ⟪f i,v⟫_ℝ = 0) ∧ Continuous F ∧
    (∀ y : I → ℝ, ∃ a b c, ∀ t, F (y,t) = quadratic a b c t) ∧
    Y =ᵐ[(P : Measure Ω)] fun x => F (fun i => W.evaluate (f i) x,W.evaluate v x)

private theorem constant (c : ℂ) : Represented W v (fun _ => c) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => c,by simp,continuous_const,?_,.rfl⟩
  intro y
  exact ⟨c,0,0,by simp [quadratic]⟩

private theorem linear (f : RealTorusL2) :
    Represented W v (fun x => (W.evaluate f x : ℂ)) := by
  obtain ⟨u,r,ho,he⟩ := projection W v f
  refine ⟨Unit,inferInstance,fun _ => u,fun p => ((p.1 () + r*p.2 : ℝ):ℂ),
    fun _ => ho,by fun_prop,?_,?_⟩
  · intro y
    exact ⟨(y () : ℂ),(r:ℂ),0,by simp [quadratic]⟩
  · filter_upwards [he] with x hx
    exact congrArg Complex.ofReal hx

private theorem pair (f g : RealTorusL2) :
    Represented W v (fun x => (W.evaluate f x : ℂ) * (W.evaluate g x : ℂ)) := by
  obtain ⟨u,r,ho,he⟩ := projection W v f
  obtain ⟨w,s,hp,hg⟩ := projection W v g
  refine ⟨Bool,inferInstance,fun b => if b then w else u,
    fun p => ((p.1 false + r*p.2 : ℝ):ℂ) * ((p.1 true + s*p.2 : ℝ):ℂ),
    ?_,by fun_prop,?_,?_⟩
  · intro b
    cases b
    · exact ho
    · exact hp
  · intro y
    refine ⟨(y false:ℂ)*(y true:ℂ),(r:ℂ)*(y true:ℂ)+(s:ℂ)*(y false:ℂ),(r:ℂ)*s,?_⟩
    intro t
    unfold quadratic
    push_cast
    ring
  · filter_upwards [he,hg] with x hx hy
    exact congrArg₂ (· * ·) (congrArg Complex.ofReal hx) (congrArg Complex.ofReal hy)

private theorem add {X Y : Ω → ℂ} (hx : Represented W v X) (hy : Represented W v Y) :
    Represented W v (X+Y) := by
  obtain ⟨I,hI,f,F,hf,hF,hq,he⟩ := hx
  obtain ⟨J,hJ,g,G,hg,hG,hr,hd⟩ := hy
  letI : Fintype I := hI
  letI : Fintype J := hJ
  let l (p : (I ⊕ J → ℝ) × ℝ) : (I → ℝ) × ℝ := ((fun i => p.1 (.inl i)),p.2)
  let r (p : (I ⊕ J → ℝ) × ℝ) : (J → ℝ) × ℝ := ((fun j => p.1 (.inr j)),p.2)
  have hl : Continuous l := by unfold l; fun_prop
  have hp : Continuous r := by unfold r; fun_prop
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,fun p => F (l p) + G (r p),
    ?_,(hF.comp hl).add (hG.comp hp),?_,?_⟩
  · rintro (i | j)
    · exact hf i
    · exact hg j
  · intro y
    obtain ⟨a,b,c,ha⟩ := hq (fun i => y (.inl i))
    obtain ⟨d,e,f,hd⟩ := hr (fun j => y (.inr j))
    refine ⟨a+d,b+e,c+f,?_⟩
    intro t
    dsimp only [l,r]
    rw [ha,hd]
    unfold quadratic
    ring
  · filter_upwards [he,hd] with x hx hy
    exact congrArg₂ (· + ·) hx hy

private theorem smul (z : ℂ) {X : Ω → ℂ} (hx : Represented W v X) :
    Represented W v (z • X) := by
  obtain ⟨I,hI,f,F,hf,hF,hq,he⟩ := hx
  refine ⟨I,hI,f,fun p => z*F p,hf,continuous_const.mul hF,?_,?_⟩
  · intro y
    obtain ⟨a,b,c,ha⟩ := hq y
    refine ⟨z*a,z*b,z*c,?_⟩
    intro t
    change z * F (y,t) = _
    rw [ha]
    unfold quadratic
    ring
  · filter_upwards [he] with x hx
    exact congrArg (z * ·) hx

theorem represent {Y : Ω → ℂ} (hy : Y ∈ chaos W) : Represented W v Y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    change ChaosTerm W y at hy
    cases hy with
    | constant z => exact constant W v z
    | linear f => exact linear W v f
    | pair f g => exact pair W v f g
  | zero => exact constant W v 0
  | add _ _ _ _ h₁ h₂ => exact add W v h₁ h₂
  | smul z _ _ h => exact smul W v z h

end Critical.Trajectory.FirstContact.Outer.Chaos

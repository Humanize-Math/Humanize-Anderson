import Critical.JointOffReplay

/-! Move the sampled tape, keeping the observation kernels fixed.
The resulting scalar has the same law, and represents exactly the
entry tested about the moving alarm center. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {β D E t : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {k : ℕ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

variable (h : Replay W φ m p k ht V D E)

def read (ψ : Test) := physicalFullKernelCellPairing ht h.T ψ univ

theorem measurable_read (ψ : Test) : Measurable (h.read ψ) :=
  measurable_physicalFullKernelCellPairing ht h.T h.measurable ψ univ

def raw (ψ : Test) (z : UnitTorus) (ω : Space Ω) :=
  h.read ψ (move (-z) (m.data W φ p.i p.r k ω))

def price (ψ : Test) (z : UnitTorus) := centeredKernelStatistic (supply P) (h.raw ψ z)

theorem shifted (ψ : Test) (z : UnitTorus) :
    IdentDistrib (h.price ψ z) (centeredKernelStatistic (supply P)
      (physicalFullKernelCellPairing ht V ψ univ)) (supply P) (supply P) := by
  let X := m.data W φ p.i p.r k
  let μ := (supply P).map X
  have pl : MeasurePreserving X (supply P) μ := ⟨m.data_measurable W φ p.i p.r k,rfl⟩
  have pr : MeasurePreserving (move (-z) ∘ X) (supply P) μ :=
    (tape_preserving W φ p.i m p.r k (-z)).comp pl
  have h₀ : IdentDistrib (move (-z) ∘ X) X (supply P) (supply P) :=
    ⟨pr.measurable.aemeasurable,pl.measurable.aemeasurable,pr.map_eq.trans pl.map_eq.symm⟩
  have he : physicalFullKernelCellPairing ht V ψ univ = h.read ψ ∘ X := by
    funext ω
    simp only [physicalFullKernelCellPairing,Function.comp_apply,read,h.same,X]
  rw [he]
  have hi := h₀.comp (h.measurable_read ψ)
  unfold price centeredKernelStatistic
  change IdentDistrib (fun ω => (h.read ψ ∘ (move (-z) ∘ X)) ω -
    ∫ w, (h.read ψ ∘ (move (-z) ∘ X)) w ∂(supply P)) _ _ _
  rw [hi.integral_eq]
  exact hi.comp (u := fun x => x - ∫ w, (h.read ψ ∘ X) w ∂(supply P))
    (measurable_id.sub measurable_const)

variable {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {r : v.Retained}

theorem exact_pair (h : Replay W φ m v.p r.k ht r.effective D E)
    (f g : C(UnitTorus,ℝ)) (z : UnitTorus) :
    h.price (pair f g) z =
      r.centered (torusTranslationIsometry z (v.vector ht f))
        (torusTranslationIsometry z (v.vector ht g)) := by
  have hx : h.raw (pair f g) z =
      r.entry (torusTranslationIsometry z (v.vector ht f))
        (torusTranslationIsometry z (v.vector ht g)) := by
    funext ω
    let u := m.data W φ v.p.i v.p.r r.k ω
    have hu : move z (move (-z) u) = u := by
      funext i
      ext x
      simp only [move,Record.Point.translateField,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        sub_neg_eq_add,sub_add_cancel]
    have hshift (a) : r.effective ω (torusTranslationIsometry z a) =
        torusTranslationIsometry z (h.T (move (-z) u) a) := by
      rw [h.same,← h.shift,hu]
    have heq : pair f g = physicalCoarseTensorTest (fun _ : Unit => (1:ℝ))
        (fun _ => f) (fun _ => g) := by
      ext x
      simp only [pair,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fintype.sum_unique,one_mul]
    rw [Visit.Retained.entry,hshift,LinearIsometryEquiv.inner_map_map,raw,read,heq,
      physicalFullKernelCellPairing_tensorTest_eq_heatPair,Fintype.sum_unique,one_mul]
    have hv : 0 < v.time := v.p.r.pos _
    have hs : v.time * ((Real.sqrt v.time)⁻¹ * (Real.sqrt v.time)⁻¹) = 1 := by
      rw [← sq,inv_pow,Real.sq_sqrt hv.le,mul_inv_cancel₀ hv.ne']
    simp only [Visit.vector,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    rw [← mul_assoc ((Real.sqrt v.time)⁻¹) _ _,← mul_assoc,hs,one_mul]
  rw [price,hx]
  rfl

end Critical.Shield.Alarm.OffBall.Replay

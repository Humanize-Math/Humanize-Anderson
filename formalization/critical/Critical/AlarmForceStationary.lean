import Critical.AlarmSourceVelocity

/-! The mean derivative column vanishes pointwise after subtraction
of the constant mode. This uses all translated copies of a prefix. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance forceStationaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


theorem Mass.shift_connector (a : RealAxis.HeatSymbol) (x : ℝ) (z : UnitTorus) (u : UnitTorusL2) :
    connector a x (torusTranslationIsometry z u) =
      torusTranslationIsometry z (connector a x u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_connector,Stay.repr_shift,Stay.repr_shift,repr_connector,mul_assoc]

variable {c x : ℝ} {p : Course (Space Ω) m} {j : ℕ}

theorem Course.Born.smooth_tape (h : p.Born W φ L B c) (hmv : MovingProbes m)
    (hj : j < p.r.k) (hl : p.r.t j ≤ radiusTime x) (hu : radiusTime x ≤ p.r.t (j+1))
    {V : Space Ω → UnitTorusOperator} (hv : p.RealizedColumn j x V) :
    ∃ T : Tape j → UnitTorusOperator, (∀ f, Measurable (fun u => T u f)) ∧
      (∀ z, V z = T (m.data W φ p.i p.r j z)) ∧
      ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
        torusTranslationIsometry a (T u f) := by
  obtain ⟨N,i,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j
  obtain ⟨b,hb,_⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj (Real.exp_pos x) hl hu
  refine ⟨fun z => (b z).effective,snapshot_measurable (m.startAt i r B c d a hn j j) b
    (m.base_ref i r B c d a hn j j) hb,?_,?_⟩
  · intro z
    obtain ⟨e,he,hz⟩ := hv z
    have h₀ : (b (u z)).U = (m.prior W r a hn y j).V z := by
      rw [hb]
      unfold u
      suffices hh : ∀ l ≤ j, (m.startAt i r B c d a hn j l).V (m.data W φ i r j z) =
          (m.prior W r a hn y l).V z from hh j le_rfl
      rintro (_|l) hh
      · rfl
      · exact m.same_potential W φ i r B c d a hn j z l (Nat.le_of_succ_le hh) (fun _ => true)
    exact hz.symm.trans (response_eq (he.trans h₀.symm))
  · intro z t f
    refine Medium.shift (p := b t) (q := b (move z t)) (transport_matrix hG z) ?_ f
    intro g
    rw [hb,hb]
    exact (hmv.replay r a hn j i B c d z t (transport_matrix hG z) j).1 g

namespace Visit.Retained

variable (r : v.Retained)

theorem smooth_times (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    v.p.r.t j ≤ radiusTime x ∧ radiusTime x ≤ v.p.r.t (j+1) := by
  constructor
  · have hb := Real.exp_le_exp.mpr hx.1
    rw [logRadius,if_pos hj,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))] at hb
    exact (Real.sqrt_le_iff.mp hb).2
  · have hb := Real.exp_le_exp.mpr hx.2
    have hu : 0 < (if j+1 ≤ r.k then v.p.r.t (j+1) else v.cut) := by
      split
      · exact v.p.r.pos _
      · exact v.positive
    rw [logRadius,Real.exp_log (Real.sqrt_pos.mpr hu)] at hb
    have hw := (pow_le_pow_left₀ (Real.exp_pos x).le hb 2).trans_eq (Real.sq_sqrt hu.le)
    split at hw
    · exact hw
    · have he : j = r.k := by omega
      subst j
      exact hw.trans r.next.le

theorem smooth_center (h : v.p.Origin W φ L B) (hmv : MovingProbes m) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    (∀ y, (∫ z, evaluation (supply P) (r.field j x) x z y ∂supply P) = 0) ∧
    ∀ y, (∫ z, evaluation (supply P) (r.velocity j x) x z y ∂supply P) = 0 := by
  obtain ⟨_,hb⟩ := h.born
  obtain ⟨hl,hu⟩ := r.smooth_times hj hx
  obtain ⟨T,hm,he,ht⟩ := hb.smooth_tape hmv ((hj.trans r.prior).trans_lt v.inside)
    hl hu (r.experiment h hj hx)
  refine ⟨tape_center W φ v.p.i m v.p.r j (r.observable h hj hx) T hm he ht x,
    tape_center W φ v.p.i m v.p.r j (r.observable_velocity h hj hx)
      (fun z => T z * connector v.p.a x * T z) ?_ ?_ ?_ x⟩
  · intro u
    exact measurable_operator_apply_random _ hm
      ((connector v.p.a x).measurable.comp (hm u))
  · intro z
    rw [velocity,he]
  · intro a t f
    simp only [ContinuousLinearMap.mul_apply,ht,shift_connector]

end Visit.Retained
end Critical.Shield.Alarm

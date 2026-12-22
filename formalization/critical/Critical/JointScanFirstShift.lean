import Critical.JointScanFirstCells
import Critical.JointScanRaw

/-! Stationarity of the centered quadratic correction. Both terms
use the same entry-zero input. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 178000


open Scan Mass
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {T α : ℝ} (hα : 0 < α)

theorem shift (h : v.p.Born W φ L B c) (hmv : MovingProbes m)
    (A : ℝ) (F G : UnitTorusL2) (z : UnitTorus) (t : ℝ) :
    let T := torusTranslationIsometry z
    (supply P).real {u | t < |Scan.amount (supply P) A (T F) (T G) (first v) u|} =
      (supply P).real {u | t < |Scan.amount (supply P) A F G (first v) u|} := by
  intro T
  have hj : 0 < v.p.r.k := (Nat.zero_le _).trans_lt v.inside
  obtain ⟨hl,hu⟩ := (full v).interval (start_region v)
  obtain ⟨V,hm,he,ht⟩ := h.smooth_tape hmv hj hl hu
    ((full v).experiment h.origin (Nat.zero_le _) (start_region v))
  let U := clip v.p.i B c
  have hm' : Measurable U :=
    (Seed.continuous_potential B v.p.i.strength v.p.i.ε (c-1)).measurable.comp (measurable_pi_apply 0)
  let J (u) := V u - U u
  have hjm (f) : Measurable (fun u => J u f) := (hm f).sub (hm'.apply_continuousLinearMap f)
  have he' (u) : first v u = J (m.data W φ v.p.i v.p.r 0 u) := by
    rw [first,he,(multiplier h u).1]
    exact (sub_eq_add_neg _ _).symm
  have ht' (u f) : J (move z u) (torusTranslationIsometry z f) =
      torusTranslationIsometry z (J u f) := by
    have hh : U (move z u) = torusTranslateOperator z (U u) := by
      unfold U clip initialEffectivePotential
      rw [torusTranslateOperator_multiplication]
      rfl
    unfold J
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ht z,hh,
      torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,map_sub]
  obtain ⟨Y,hY,h₁,h₂⟩ := coupled W φ m v.p.i v.p.r (le_refl 0) A F G z _ J hjm he' ht'
  let D := m.data W φ v.p.i v.p.r 0
  let s := {u | t < |Y u|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hY.abs
  have hi := tape_preserving W φ v.p.i m v.p.r 0 z
  have hd := m.data_measurable W φ v.p.i v.p.r 0
  unfold T
  rw [h₁,h₂]
  change (supply P).real (D ⁻¹' s) = (supply P).real ((move z ∘ D) ⁻¹' s)
  rw [measureReal_def,measureReal_def,← Measure.map_apply hd hs,
    ← Measure.map_apply (hi.measurable.comp hd) hs,← Measure.map_map hi.measurable hd,hi.map_eq]

def centered (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (f g : EuclideanRealL2) :=
  centeredKernelStatistic (supply P) (Scan.sample hα v j f g (first v))

theorem test_law (h : v.p.Born W φ L B c) (hmv : MovingProbes m)
    (j : ℕ) (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Scan.Probe v.radius T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair (Scan.profile hα v j e he) (Scan.profile hα v j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * centered hα v j e.test g.test z|} =
      (supply P).real {z | t < |test v d z|} := by
  let c := (Scan.weight e g)⁻¹
  let F := Scan.profile hα v j e he
  let G := Scan.profile hα v j g hg
  let T := torusTranslationIsometry v.site.z
  have hc : ∀ z, c * centered hα v j e.test g.test z =
        Scan.amount (supply P) c (T F) (T G) (first v) z := by
    intro z
    simp only [centered,Scan.amount,centeredKernelStatistic,sample_eq hα j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : test v d = Scan.amount (supply P) c F G (first v) := by
    simp only [test,Scan.amount,hd]
    rfl
  change (supply P).real {z | t < |c * centered hα v j e.test g.test z|} = _
  simp only [hc,hh]
  exact shift h hmv c F G v.site.z t

end Critical.Shield.Alarm.OffBall.Source.Boot

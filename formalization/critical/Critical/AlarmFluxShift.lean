import Critical.AlarmFluxProbe
import Critical.JointScanCentered

/-! The marked multiplier is stationary on the same tape as the
ordinary field. Its centered law can be read at the origin. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

def form (K U : UnitTorusOperator) := (1+U*K)*(1+K*U)

theorem form_apply (K U : UnitTorusOperator) (f : UnitTorusL2) :
    form K U f = (f + K (U f)) + U (K (f + K (U f))) := rfl

theorem form_tape (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    ∃ U : Tape j → UnitTorusOperator, (∀ f, Measurable (fun u => U u f)) ∧
      (∀ z, J r j x z = U (m.data W φ v.p.i v.p.r j z)) ∧
      ∀ a u f, U (move a u) (torusTranslationIsometry a f) =
        torusTranslationIsometry a (U u f) := by
  obtain ⟨_,hb⟩ := ho.born
  obtain ⟨U,hm,he,ht⟩ := hb.smooth_tape hmv ((hj.trans r.prior).trans_lt v.inside)
    (r.interval hx).1 (r.interval hx).2 (r.experiment ho hj hx)
  let K := Flux.K v x
  have hk (a : UnitTorus) (f : UnitTorusL2) :
      K (torusTranslationIsometry a f) = torusTranslationIsometry a (K f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold K Flux.K
    rw [green_repr _ (Mass.pos _),Stay.repr_shift,Stay.repr_shift,green_repr _ (Mass.pos _),mul_assoc]
  refine ⟨fun u => form K (U u),?_,?_,?_⟩
  · intro f
    have hh : Measurable (fun u => f + K (U u f)) :=
      measurable_const.add (K.measurable.comp (hm f))
    exact hh.add (measurable_operator_apply_random U hm (K.measurable.comp hh))
  · intro z
    have hf : Flux.field v j false x z = r.field j x z := by
      obtain ⟨p⟩ := r.exists_field ho.regular hj hx z
      rw [(Flux.compatible ho p).2,r.field_eq _ _ _ p]
    change form K (Flux.field v j false x z) = _
    rw [hf,he]
  · intro a u f
    rw [form_apply,form_apply,ht,hk,← map_add,hk,ht,← map_add]

theorem centered_law (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (c : ℝ) (F : UnitTorusL2) (z : UnitTorus) (t : ℝ) :
    let T := torusTranslationIsometry z
    (supply P).real {u | t < |Scan.amount (supply P) c (T F) (T F) (J r j x) u|} =
      (supply P).real {u | t < |Scan.amount (supply P) c F F (J r j x) u|} := by
  intro T
  obtain ⟨U,hm,he,ht⟩ := form_tape r ho hmv hj hx
  obtain ⟨Y,hY,h₁,h₂⟩ := Scan.coupled W φ m v.p.i v.p.r (le_refl j) c F F z _ U hm he (ht z)
  let D := m.data W φ v.p.i v.p.r j
  let s := {u | t < |Y u|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hY.abs
  have hi := tape_preserving W φ v.p.i m v.p.r j z
  have hd := m.data_measurable W φ v.p.i v.p.r j
  unfold T
  rw [h₁,h₂]
  change (supply P).real (D ⁻¹' s) = (supply P).real ((move z ∘ D) ⁻¹' s)
  rw [measureReal_def,measureReal_def,← Measure.map_apply hd hs,
    ← Measure.map_apply (hi.measurable.comp hd) hs,← Measure.map_map hi.measurable hd,hi.map_eq]

theorem measured {α T : ℝ} (ha : 0 < α) (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (j : ℕ) (e : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Scan.Probe v.radius T)
    (hd : ∀ V, d.eval V = (Scan.weight e e)⁻¹ *
      Flux.pair (Scan.profile ha v j e he) (Scan.profile ha v j e he) V) (t : ℝ) :
    (supply P).real {z | t < |(Scan.weight e e)⁻¹ *
      centeredKernelStatistic (supply P) (v.markedAt j ha e.test) z|} =
      (supply P).real {z | t < |reading (full v) d (v.j-j) (Scan.top v j) z|} := by
  let w := (v.radius^2)⁻¹
  let c := (Scan.weight e e)⁻¹
  let F := Scan.profile ha v j e he
  let T := torusTranslationIsometry v.site.z
  let U := J (full v) (v.j-j) (Scan.top v j)
  have heq (z : Space Ω) : c * v.markedAt j ha e.test z = w*c * Flux.pair (T F) (T F) (U z) := by
    have hh := Scan.sample_eq ha j e e he he U z
    change v.time * Flux.pair _ _ (U z) = Flux.pair (T F) (T F) (U z) at hh
    have hw : w*v.time = 1 := by
      have ht : v.radius^2 = v.time := Real.sq_sqrt (v.p.r.pos _).le
      rw [show w = (v.radius^2)⁻¹ from rfl,ht,inv_mul_cancel₀ (show 0 < v.time from v.p.r.pos _).ne']
    rw [← hh,← mul_assoc (w*c),mul_right_comm w c,hw,one_mul]
    rw [Flux.marked h]
    rfl
  have hc z : c * centeredKernelStatistic (supply P) (v.markedAt j ha e.test) z =
      Scan.amount (supply P) (w*c) (T F) (T F) U z := by
    simp only [Scan.amount,centeredKernelStatistic,mul_sub,← integral_const_mul,heq]
  have hu : reading (full v) d (v.j-j) (Scan.top v j) =
      Scan.amount (supply P) (w*c) F F U := by
    unfold reading Scan.amount
    apply congrArg (centeredKernelStatistic (supply P))
    funext z
    change w*d.eval (U z) = _
    rw [hd,← mul_assoc]
  have h₀ : v.j-j ≤ (full v).k := Nat.sub_le _ _
  have hx : Scan.top v j ∈ Icc ((full v).logRadius (v.j-j)) ((full v).logRadius (v.j-j+1)) :=
    right_mem_Icc.mpr ((full v).ordered _ h₀)
  change (supply P).real {z | t < |c * centeredKernelStatistic (supply P) (v.markedAt j ha e.test) z|} = _
  simp only [hc,hu]
  exact centered_law (full v) h hmv h₀ hx (w*c) F v.site.z t

end Critical.Shield.Alarm.OffBall.Source.Mark


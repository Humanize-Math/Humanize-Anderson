import Critical.AlarmFluxMixPolar

/-! Local paired columns on the actual prefix tape. Constants work
simultaneously for both signs of the ordinary field. -/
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
local notation "μ" => supply P

theorem twist_eval {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {V U : Z → UnitTorusOperator} (h : SymField V) (g : SymField U)
    (x s : ℝ) (z : Z) (p : UnitTorus) :
    evaluation ν (twist V U x s) x z p =
      s • evaluation ν V x z p + (radiusTime x)⁻¹ • evaluation ν U x z p := by
  unfold evaluation twist unitHeat
  rw [center_add ν (h.smul s) (g.smul _),center_scale,center_scale,inner_add_right,
    ← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_smul_right]
  rfl

def pairedField (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x s : ℝ) :=
  twist ((full v).field j x) (J (full v) j x) x s

theorem twist_stationary (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ v.j) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1))) (s : ℝ) :
    Observable (pairedField v j x s) ∧
    (∀ p, (∫ z, evaluation μ (pairedField v j x s) x z p ∂μ) = 0) ∧
    ∀ z f, unitTorusL2Conjugation (pairedField v j x s z f) =
      pairedField v j x s z (unitTorusL2Conjugation f) := by
  obtain ⟨h,g⟩ := sym_fields (full v) ho hj hx
  obtain ⟨_,hb⟩ := ho.born
  obtain ⟨T,ht,he,ht'⟩ := hb.smooth_tape hmv (hj.trans_lt v.inside)
    ((full v).interval hx).1 ((full v).interval hx).2 ((full v).experiment ho hj hx)
  obtain ⟨U,hu,hU,hu'⟩ := form_tape (full v) ho hmv hj hx
  have hh := (h.twisted g x s).observed
  refine ⟨hh,tape_center W φ v.p.i m v.p.r j hh (twist T U x s)
    (fun f => ((measurable_const (a := s)).smul (ht f)).add
      ((measurable_const (a := (radiusTime x)⁻¹)).smul (hu f)))
    ?_ ?_ x,?_⟩
  · intro z
    simp only [twist,Pi.add_apply,Pi.smul_apply,he,hU]
  · intro a u f
    simp only [twist,Pi.add_apply,Pi.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ht',hu',map_add,← Complex.coe_smul,map_smul]
  intro z f
  simp only [pairedField,twist,Pi.add_apply,Pi.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_add,map_smul,
    Scan.field_real (full v) ho hj hx,J_real (full v) ho hj hx]

private theorem grow_source {p : Course (Space Ω) m}
    {w H A c b : ℝ} {U : Space Ω → Test}
    (h : HasTape W φ m p j w H c U) (hw : 0 < w) (hh : 0 ≤ H) (ha : H ≤ A) (hb : b ≤ c) :
    HasTape W φ m p j w A b U := by
  obtain ⟨K,hK,hl,rfl⟩ := h
  exact ⟨K,hK,loose (hl.slower hw hh hb) ha,rfl⟩

theorem paired_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (L B : ℝ) :
    ∃ H b N : ℝ, 0 ≤ H ∧ 0 < b ∧
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {c : ℝ}, |c| ≤ 1 →
      HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ pairedField v j x c) := by
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.tape_sources (L := L) (B := B) W φ m h he (1/8)
  refine ⟨2*(H₁+H₂),min c₁ c₂,max N₁ N₂,by positivity,lt_min hc₁ hc₂,?_⟩
  intro s v ho hn j hj x hx c hc
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hu := ((full v).interval hx).2.trans (v.p.r.unit _ (hj.trans_lt v.inside))
    unfold radiusTime
    linarith only [hu]
  have hw : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have h₃ := hw₁ ho (le_of_max_le_left hn) (full v) j hj x hx (Force.eighth x) hw.le hw.ge ht
  have h₄ := hw₂ ho (le_of_max_le_right hn) (full v) j hj x hx (Force.eighth x) hw.le hw.ge ht
  exact twisted_tape (v := v)
    (grow_source h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂) (min_le_left _ _))
    (grow_source h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁) (min_le_right _ _)) hc

end Critical.Shield.Alarm.OffBall.Source.Mark


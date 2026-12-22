import PaperAlignment.ShapeAlarmTape

/-! Simultaneous construction of the four tape channels. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixReadN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


local instance instShapeAlarmAlarmFluxMixReadN2 : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "μ" => supply P

private theorem grow_source {p : Course (Space Ω) m}
    {w H A c b : ℝ} {U : Space Ω → Test}
    (h : HasTape W φ m p j w H c U) (hw : 0 < w) (hh : 0 ≤ H) (ha : H ≤ A) (hb : b ≤ c) :
    HasTape W φ m p j w A b U := by
  obtain ⟨K,hK,hl,rfl⟩ := h
  exact ⟨K,hK,loose (hl.slower hw hh hb) ha,rfl⟩

theorem segment_paired_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (L B : ℝ) :
    ∃ H b N : ℝ, 0 ≤ H ∧ 0 < b ∧
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {c : ℝ}, |c| ≤ 1 →
      HasTape W (segment φ ψ tₛ htₛ) m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ pairedField v j x c) := by
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  refine ⟨2*(H₁+H₂),min c₁ c₂,max N₁ N₂,by positivity,lt_min hc₁ hc₂,?_⟩
  intro tₛ htₛ s v ho hn j hj x hx c hc
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hu := ((full v).interval hx).2.trans (v.p.r.unit _ (hj.trans_lt v.inside))
    unfold radiusTime
    linarith only [hu]
  have hw : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have h₃ := hw₁ htₛ ho (le_of_max_le_left hn) (full v) j hj x hx (Force.eighth x) hw.le hw.ge ht
  have h₄ := hw₂ htₛ ho (le_of_max_le_right hn) (full v) j hj x hx (Force.eighth x) hw.le hw.ge ht
  exact twisted_tape (v := v)
    (grow_source h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂) (min_le_left _ _))
    (grow_source h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁) (min_le_right _ _)) hc

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixTapesN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

theorem segment_lift_heat (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (L B : ℝ) :
    ∃ H b N : ℝ, 0 ≤ H ∧ 0 < b ∧
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      HasTape W (segment φ ψ tₛ htₛ) m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ (full v).field j x) ∧
      HasTape W (segment φ ψ tₛ htₛ) m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ patchField v j x) := by
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨K,hK,hk⟩ := unit_local he
  let b := min (min c₁ c₂) (2/3)
  let H := H₁+H₂+(2/(10*q.setup.δ))^2*K
  have h₀ := mul_nonneg (sq_nonneg (2/(10*q.setup.δ))) hK
  have h₁ : H₁ ≤ 2*H := by unfold H; linarith only [hH₁,hH₂,h₀]
  have h₂ : H₂ ≤ H := by unfold H; linarith only [hH₁,h₀]
  refine ⟨2*H,b,max N₁ N₂,hH₁.trans h₁,lt_min (lt_min hc₁ hc₂) (by norm_num),?_⟩
  intro tₛ htₛ s v ho hn j hj x hx
  have hu := ((full v).interval hx).2.trans (v.p.r.unit _ (hj.trans_lt v.inside))
  have ht : 4*(radiusTime x/8) ≤ 1 := by unfold radiusTime; linarith only [hu]
  have hw : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  obtain ⟨F,hF,hf,he₁⟩ := hw₁ htₛ ho (le_of_max_le_left hn) (full v) j hj x hx
    (Force.eighth x) hw.le hw.ge ht
  obtain ⟨G,hG,hg,he₂⟩ := hw₂ htₛ ho (le_of_max_le_right hn) (full v) j hj x hx
    (Force.eighth x) hw.le hw.ge ht
  have ht₀ := hk (Real.exp_pos x)
    (le_of_sq_le_sq (by rw [one_pow]; exact hu) zero_le_one) (by linarith only [hu])
  have ht₁ : Source.Local (fun _ : Tape 0 => (radiusTime x)⁻¹ • raw (Force.eighth x) 1)
      (Real.exp x) K (2/3) := by
    have hey {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (h : u = t) :
        raw hu 1 = raw ht 1 := by subst u; rfl
    rw [hey (mul_pos he (sq_pos_of_pos (Real.exp_pos x))) (Force.eighth x) hw] at ht₀
    exact ht₀
  refine ⟨⟨_,hF,loose (hf.slower (Real.exp_pos x) hH₁
    ((min_le_left _ _).trans (min_le_left _ _))) h₁,he₁⟩,patch_tape ho hj hx
    ⟨_,hG,loose (hg.slower (Real.exp_pos x) hH₂
      ((min_le_left _ _).trans (min_le_right _ _))) h₂,he₂⟩
    (ht₁.slower (Real.exp_pos x) hK (min_le_right _ _)) hK (le_add_of_nonneg_left
      (add_nonneg hH₁ hH₂))⟩

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixBundleN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

theorem segment_bundle_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ H b D c N : ℝ, 0 ≤ H ∧ 0 < b ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      Base W (segment φ ψ tₛ htₛ) v j x H b ∧ Link (Gaussian.link v.p.a x) (Real.exp x) D c := by
  obtain ⟨H,b,N,hH,hb,hb₀⟩ := segment_lift_heat W φ ψ m h L B
  obtain ⟨D,c,hd,hc,hl⟩ := Gaussian.link_bound
  obtain ⟨A,a,hA,ha,h₁⟩ := local_flow hc hb hd hH
  obtain ⟨E,e,hE,he,h₂⟩ := local_mixed hc hb hd hH
  obtain ⟨M,hm⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  let K := max H (max A E)
  let d := min b (min a e)
  refine ⟨K,d,D,c,max N (2*M),le_max_of_le_left hH,lt_min hb (lt_min ha he),hd,hc,?_⟩
  intro tₛ htₛ s v ho hn j hj x hx
  obtain ⟨hf,hg⟩ := hb₀ htₛ ho (le_of_max_le_left hn) hj hx
  obtain ⟨u,t⟩ := originals ho hmv hj hx
  have hN : M ≤ v.p.N := by linarith only [le_of_max_le_right hn,ho.high]
  have hw := ((full v).interval hx).2
  have hj' := hj.trans_lt v.inside
  have hw' : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hw.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hm v.p.N hN v.p.i ho.start.low).patch v.p.r _ hj')
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hlink : Link (Gaussian.link v.p.a x) (Real.exp x) D c := by rw [hs]; exact hl hG x hw' hπ
  have hr (f) : unitTorusL2Conjugation (connector v.p.a x f) =
      connector v.p.a x (unitTorusL2Conjugation f) := by
    rw [hs]; exact Force.connector_real hG x f
  have hy := m.data_measurable W (segment φ ψ tₛ htₛ) v.p.i v.p.r j
  have hd₁ : H ≤ K := le_max_left _ _
  have hd₂ : d ≤ b := min_le_left _ _
  have ha₁ : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ha₂ : d ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : E ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have he₂ : d ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨(u.deck hf).enlarge hH hd₁ hd₂, (t.deck hg).enlarge hH hd₁ hd₂,?_,?_⟩,hlink⟩
  · obtain ⟨F,hF,hFl,hFe⟩ := hf
    have hu : Replay (m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r j) ((full v).velocity j x) :=
      u.square v.p.a x hr hy
    refine hu.deck ⟨_,?meas,loose
      ((h₁ (Real.exp_pos _) hlink hFl).slower (Real.exp_pos _) hA ha₂) ha₁,?_⟩
    case meas => exact triple_measurable hF _
    funext z
    exact (velocity_pair v.p.a x _ (u.field.sym z) (u.real z)).trans
      (congrArg (Source.triple _) (congrFun hFe z))
  obtain ⟨F,hF,hFl,hFe⟩ := hf
  obtain ⟨G',hG',hGl,hGe⟩ := hg
  have hu : Replay (m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r j) (pulseField v j x) := u.cross t v.p.a x hr hy
  refine hu.deck ⟨_,?meas,loose
    ((h₂ (Real.exp_pos _) hlink hFl hGl).slower (Real.exp_pos _) hE he₂) he₁,?_⟩
  case meas => exact cross_measurable hF hG' _
  funext z
  have heq := Mark.mixed_eq v.p.a x _ _ (u.field.sym z) (u.real z) (t.field.sym z) (t.real z) 1
  rw [one_smul,one_smul] at heq
  exact heq.trans (congrArg₂ (mixedSlot _) (congrFun hFe z) (congrFun hGe z))

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixBaselineN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}


theorem segment_coarse_discrepancy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C N : ℝ, 0 ≤ C ∧
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {y : ℝ}, Real.exp x ≤ Real.exp y / 2 → Real.exp y ≤ 1/2 → ∀ p l,
        discrepancy (full v) y p l j x ≤ C*(Real.exp x/Real.exp y) := by
  obtain ⟨H,b,D,γ,N,hH,hb,hD,hγ,hbase⟩ := segment_bundle_bound W φ ψ m h hmv L B
  obtain ⟨M,hd⟩ := spatial_cost (half_pos hb)
  let α := b/(256*Real.pi)
  let R := max (128*Real.pi) (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  have hr : 0 ≤ R := by unfold R; positivity
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨C,hC,hc⟩ := mix_heat_coarse hb hH (show 0 ≤ 2*H*M by have := hd.bound; positivity) hr hα
  refine ⟨C,N,hC,?_⟩
  intro tₛ htₛ s v ho hn j hj x hx y hxy hy p l
  let T := patchField v j x
  have d := (hbase htₛ ho hn hj hx).1.mark
  have ht := (sym_fields (full v) ho hj hx).2
  have hg : ∀ z a, readRow a (raw (Force.eighth x) (T z)) = evaluation μ T x z a := by
    intro z a
    rw [readRow_raw _ _ _ (d.real z),evaluation]
    unfold T patchField
    rw [centered_residual _ ht]
    rfl
  have hF (z a u) : |raw (Force.eighth x) (T z) (a,u)| ≤
      H*(Real.exp x)⁻¹^6*edge b (Real.exp x) a u := by
    obtain ⟨F,_,hF,he⟩ := d.localize
    change |(raw (Force.eighth x) ∘ patchField v j x) z (a,u)| ≤ _
    rw [he]
    exact hF.edges _ a u
  have hR : InRange μ T x (2*H*M) (2*H*M) R α :=
    d.read ho hj hx hH (le_max_left _ _) (le_max_right _ _) hd
  refine le_trans (le_of_eq ?_) (hc hxy hy hF hg (d.field.observed.eval_meas μ x) hR p l)
  unfold discrepancy
  apply integral_congr_ae
  filter_upwards with z
  let c := meanJ (full v) j x
  change _ = |heatPoint y p l (radiusTime x • ((radiusTime x)⁻¹ •
    (J (full v) j x z - (c:ℂ) • (1:UnitTorusOperator))))|
  rw [smul_inv_smul₀ (Mass.pos x).ne',Complex.coe_smul,map_sub,map_smul,smul_eq_mul]

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixBlockN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

theorem segment_thin_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B →
      1 ≤ v.p.i.length → ∀ {j}, j ≤ v.j → ∀ {x : ℝ},
      x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {i k : ℕ}, 514 ≤ i+k → ∀ {V U : Space Ω → UnitTorusOperator},
      Thin W (segment φ ψ tₛ htₛ) v j x H b (K*tiny v.p.i.length^i) V →
      Thin W (segment φ ψ tₛ htₛ) v j x H b (K*tiny v.p.i.length^k) U →
      volumeCost (pairSource (supply P) V U x) ≤ C*tiny v.p.i.length / v.p.i.length := by
  let R := Deck.rowConstant
  have hR : 0 < R := Deck.rowConstant_pos
  obtain ⟨M,hd⟩ := spatial_cost (half_pos hb)
  let α := b/(256*Real.pi)
  let D := max (128*Real.pi) (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  let E := 2*(2*H)*M
  have he : 0 ≤ E := by have := hd.bound; unfold E; positivity
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨C,hc⟩ := spatial_cost (show 0 < α/769 by positivity)
  have hc' := hc.bound
  refine ⟨priceRate ((R*K)^2) E E D α * C,by unfold priceRate; positivity,?_⟩
  intro tₛ htₛ s v ho hn j hj x hx i k hi V U h g
  have hu := le_max_left (128*Real.pi) (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  have hl := le_max_right (128*Real.pi) (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  have h₀ : H ≤ 2*H := by linarith
  have h₁ := (h.1.enlarge hH h₀ le_rfl).read ho hj hx (by positivity) hu hl hd
  have h₂ := (g.1.enlarge hH h₀ le_rfl).read ho hj hx (by positivity) hu hl hd
  have h₃ := (h.1.join g.1).read ho hj hx (by positivity) hu hl hd
  have ht := tiny_pos v.p.i.length_pos
  refine pair_rms (A := R*(K*tiny v.p.i.length^i)) (B := R*(K*tiny v.p.i.length^k))
    h.1.field g.1.field h₁ h₂ h₃ (by positivity) (by positivity)
    (h.1.rms hH hb (by positivity) h.2) (g.1.rms hH hb (by positivity) g.2)
    he he hα hn (sq_nonneg _) ?_ hc
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le (tiny_small hn) hi) (sq_nonneg (R*K)))
  rw [pow_add]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
end

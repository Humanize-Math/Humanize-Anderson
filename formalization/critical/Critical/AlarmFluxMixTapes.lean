import Critical.AlarmFluxMixReplay
import Critical.AlarmFluxUnit
import Critical.AlarmFluxConstantBound

/-! Locality survives subtracting the spatially constant stationary
mark. All constants are uniform on the prefix. -/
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
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}


theorem Replay.deck (h : Replay (m.data W φ v.p.i v.p.r j) V)
    (ht : HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ V)) :
    Deck W φ v j x H b V := by
  obtain ⟨T,hm,he,hr⟩ := h.tape
  exact ⟨h.field,h.real,tape_center W φ v.p.i m v.p.r j h.field.observed T hm he hr x,ht⟩

theorem originals (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ v.j) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1))) :
    Replay (m.data W φ v.p.i v.p.r j) ((full v).field j x) ∧
    Replay (m.data W φ v.p.i v.p.r j) (patchField v j x) := by
  obtain ⟨h,g⟩ := sym_fields (full v) ho hj hx
  obtain ⟨_,hb⟩ := ho.born
  have h₁ := hb.smooth_tape hmv (hj.trans_lt v.inside)
    ((full v).interval hx).1 ((full v).interval hx).2 ((full v).experiment ho hj hx)
  have h₂ : Replay (m.data W φ v.p.i v.p.r j) (J (full v) j x) :=
    ⟨g,J_real (full v) ho hj hx,form_tape (full v) ho hmv hj hx⟩
  exact ⟨⟨h,Scan.field_real (full v) ho hj hx,h₁⟩,h₂.residual μ x⟩

theorem constant_local {w A c : ℝ} {T : Test} (h : Source.Local (fun _ : Tape 0 => T) w H b)
    (hh : 0 ≤ H) (ha : |c| ≤ A) : Source.Local (fun _ : Tape j => c • T) w (A*H) b := by
  have hp := (abs_nonneg _).trans ha
  constructor
  · intro _ y z
    rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul ha (h.decay (fun _ => 0) y z) (abs_nonneg _) hp).trans_eq (by ring)
  intro R hr z u t he y p hy hp'
  rw [sub_self,abs_zero]
  positivity

theorem patch_tape (ho : v.p.Origin W φ L B)
    (hj : j ≤ v.j) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)))
    (hs : HasTape W φ m v.p j (Real.exp x) H b
      (sample (Force.eighth x) (full v) j x))
    (hf : Source.Local (fun _ : Tape 0 => (radiusTime x)⁻¹ • raw (Force.eighth x) 1)
      (Real.exp x) K b) (hk : 0 ≤ K) (hh : (2/(10*q.setup.δ))^2*K ≤ H) :
    HasTape W φ m v.p j (Real.exp x) (2*H) b (raw (Force.eighth x) ∘ patchField v j x) := by
  obtain ⟨G,hG,hg,he⟩ := hs
  have ha := constant_bound (full v) ho hj hx
  let c := meanJ (full v) j x
  let T := (radiusTime x)⁻¹ • raw (Force.eighth x) 1
  have hc : Source.Local (fun _ : Tape j => c • T) (Real.exp x) H b :=
    loose (constant_local hf hk ha) hh
  refine ⟨fun u => G u - c • T,hG.sub ((c • T).continuous.measurable.comp measurable_fst),hg.sub hc,?_⟩
  funext z
  change raw _ ((radiusTime x)⁻¹ • (J (full v) j x z - (c:ℂ) • (1:UnitTorusOperator))) =
    G (m.data W φ v.p.i v.p.r j z) - c • T
  have hz : (radiusTime x)⁻¹ • raw (Force.eighth x) (J (full v) j x z) =
    G (m.data W φ v.p.i v.p.r j z) := congrFun he z
  rw [raw_smul,raw_sub,Complex.coe_smul,raw_smul,smul_sub,hz,smul_comm]
  
theorem lift_heat (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (L B : ℝ) :
    ∃ H b N : ℝ, 0 ≤ H ∧ 0 < b ∧
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ (full v).field j x) ∧
      HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ patchField v j x) := by
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨K,hK,hk⟩ := unit_local he
  let b := min (min c₁ c₂) (2/3)
  let H := H₁+H₂+(2/(10*q.setup.δ))^2*K
  have h₀ := mul_nonneg (sq_nonneg (2/(10*q.setup.δ))) hK
  have h₁ : H₁ ≤ 2*H := by unfold H; linarith only [hH₁,hH₂,h₀]
  have h₂ : H₂ ≤ H := by unfold H; linarith only [hH₁,h₀]
  refine ⟨2*H,b,max N₁ N₂,hH₁.trans h₁,lt_min (lt_min hc₁ hc₂) (by norm_num),?_⟩
  intro s v ho hn j hj x hx
  have hu := ((full v).interval hx).2.trans (v.p.r.unit _ (hj.trans_lt v.inside))
  have ht : 4*(radiusTime x/8) ≤ 1 := by unfold radiusTime; linarith only [hu]
  have hw : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  obtain ⟨F,hF,hf,he₁⟩ := hw₁ ho (le_of_max_le_left hn) (full v) j hj x hx
    (Force.eighth x) hw.le hw.ge ht
  obtain ⟨G,hG,hg,he₂⟩ := hw₂ ho (le_of_max_le_right hn) (full v) j hj x hx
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


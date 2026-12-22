import Critical.AlarmFluxProbe
import Critical.JointScanWindow

/-! At the retained cutoff the relative radius already pays for
the deterministic moment of the field with one mark. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T : ℝ}

theorem coarse_moments {w H b N : ℝ} {j : ℕ} (hw : 0 < w) (hb : 0 < b) (hh : 0 ≤ H)
    (hn : 1 ≤ N) {F : Tape j → Test} (hf : Measurable (joint F)) (hl : Local F w H b)
    {Y : Space Ω → Tape j} (hy : Measurable Y) :
    Moments (supply P) Y F w N (H*loss b) 1 := by
  intro x y p hp
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y w x y) :=
    (measurable_physicalKernelScaleEnvelope hw _ hm').comp (measurable_const.prodMk measurable_id)
  have he (z) : |envelopeAt F Y w x y z| ≤ H*loss b := by
    change |w^6*(1+dist x y/w)^16*F (Y z) (x,y)| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < w^6*(1+dist x y/w)^16)]
    have hd := hl.decay (Y z) x y
    rw [← neg_mul] at hd
    refine (mul_le_mul_of_nonneg_left (hd.trans
      (mul_le_mul_of_nonneg_left (edge_polynomial hb hw x y) (by positivity))) (by positivity)).trans_eq ?_
    unfold physicalNonlinearWeight
    field_simp
    ring
  have hC : 0 ≤ H*loss b := by unfold loss; positivity
  have he' (z) := pow_le_pow_left₀ (abs_nonneg _) (he z) p
  have hi := integrable_const (μ := supply P) ((H*loss b)^p)
  have hu : Integrable (fun z => |envelopeAt F Y w x y z|^p) (supply P) := by
    refine hi.mono' (hF.abs.pow_const p).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact he' z
  refine ⟨hu,(integral_mono hu hi he').trans ?_⟩
  rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  apply pow_le_pow_left₀ hC
  apply le_mul_of_one_le_right hC
  rw [amount,one_mul]
  exact (Real.one_le_sqrt.mpr (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans
    (le_add_of_nonneg_left (Increment.small_nonneg hn 8))

theorem coarse_scale {N : ℝ} (hn : 1 ≤ N) : Scale N (N^(-20:ℝ)) 1 := by
  have hp := zero_lt_one.trans_le hn
  have hs := Real.sqrt_pos.mpr hp
  have hb : N^(-20:ℝ) ≤ N⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  refine ⟨zero_lt_one,?_⟩
  rw [one_mul]
  calc
    _ ≤ (N⁻¹)^2*Real.sqrt N := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb _) hs.le
    _ ≤ 1/Real.sqrt N := by
      rw [le_div_iff₀ hs,mul_assoc,← sq,Real.sq_sqrt hp.le]
      field_simp
      exact (div_le_one (by positivity)).mpr (by nlinarith only [hn])
    _ ≤ Increment.small N 8 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hn)))
    _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)

theorem coarse (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (u : v.Retained) (d : Scan.Probe v.radius T), (Base.grain u).a ≤ d.stop →
      Nonempty (Increment.Marked (supply P)
        (reading (full v) d u.k (Base.grain u).a) v.p.i.length
        (Real.exp (Base.grain u).a/v.radius) C 8) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.tape_sources (L := L) (B := B) W φ m h
    (by norm_num : (0:ℝ)<1/8) (1/8)
  obtain ⟨C,hC,hc⟩ := Mark.colored W φ m hl hb hb' hH htest
    (by unfold loss; positivity : 0 ≤ H*loss b)
  refine ⟨C,max N₁ 1,hC,?_⟩
  intro s v ho hlen u d hs
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  let x := (Base.grain u).a
  have hw := Real.exp_pos x
  have hj : u.k < v.p.r.k := u.prior.trans_lt v.inside
  obtain ⟨ht₀,ht₁⟩ := (full v).interval (Base.grain u).inside
  have he : Real.exp x = v.p.i.length^(-20:ℝ)*v.radius := by
    change Real.exp (Real.log (Real.sqrt v.cut)) = _
    rw [Real.exp_log (Real.sqrt_pos.mpr v.positive),Visit.cut,
      Real.sqrt_sq (mul_nonneg (Real.rpow_pos_of_pos v.p.i.length_pos _).le (Real.sqrt_nonneg _))]
    rfl
  have hq : Real.exp x/v.radius = v.p.i.length^(-20:ℝ) := by
    rw [he,mul_div_cancel_right₀ _ v.radius_pos.ne']
  have hu : Real.exp x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]; exact ht₁.trans (v.p.r.unit _ hj)) zero_le_one
  have hr : Real.exp x ≤ v.radius := by
    rw [he]
    exact mul_le_of_le_one_left v.radius_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hσ : Scale v.p.i.length (Real.exp x/v.radius) 1 := by
    rw [hq]
    exact coarse_scale hn
  obtain ⟨F,hF,hlocal,heq⟩ := htape ho hn₁ (full v) u.k u.prior x
    (Base.grain u).inside (Force.eighth x)
    (by unfold radiusTime; linarith) (by unfold radiusTime; linarith)
    (by unfold radiusTime; nlinarith only [hu,hw])
  have hm := coarse_moments (P := P) hw hb' hH hn hF hlocal
    (m.data_measurable W φ v.p.i v.p.r u.k)
  have hp := d.left x hs
  unfold reading
  rw [← placed d _ hs]
  change Nonempty (Increment.Marked _ (fun z => (Real.exp x/v.radius)^2 * observed (supply P) id
    (fun z => sample (Force.eighth x) (full v) u.k x z) _ z) _ _ _ _)
  rw [heq]
  generalize hp' : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',r,_,_,_,_,_,rfl⟩ := ho
  exact hc i r hj hn hw hu hr ht₀ hσ F hF hlocal hm _ hp

end Critical.Shield.Alarm.OffBall.Source.Mark


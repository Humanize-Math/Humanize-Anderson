import PaperAlignment.ShapeCoupling

/-! Shape comparison for dilations at the level of laws, with no restriction
on the speed of the two little-o errors. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open TwoLoop.Return.FinitePart
variable {a : ℝ} (ha : 0 < a)

def change (i : Cutoff) : Cutoff :=
  if h : i.ε * a < 1 then
    let L := logCutoff (i.ε * a)
    have hL : 0 < L := Real.log_pos ((lt_div_iff₀ (mul_pos i.positive ha)).mpr (by simpa using h))
    ⟨i.ε * a, coupling i.strength i.ε * Real.sqrt L, mul_pos i.positive ha, h,
      mul_pos (div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)) (Real.sqrt_pos.mpr hL)⟩
  else i

theorem change_spec (i : Cutoff) (h : i.ε * a < 1) :
    (change ha i).ε = i.ε * a ∧
    coupling (change ha i).strength (change ha i).ε = coupling i.strength i.ε ∧
    (change ha i).length = i.length - Real.log a ∧
    (change ha i).y = i.y := by
  have he : (change ha i).ε = i.ε * a := by simp [change,h]
  have hl := (change ha i).length_pos
  have hg : (change ha i).strength = coupling i.strength i.ε * Real.sqrt (change ha i).length := by
    simp [change,h,Cutoff.length]
  refine ⟨he,?_,?_,?_⟩
  · rw [hg]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hl).ne'
  · simp only [Cutoff.length,logCutoff,he,one_div,Real.log_inv,
      Real.log_mul i.positive.ne' ha.ne']
    ring
  · rw [Cutoff.y,Cutoff.y,hg,mul_pow,Real.sq_sqrt hl.le]
    change _ / ((i.strength / Real.sqrt i.length)^2 * _) = _
    rw [div_pow,Real.sq_sqrt i.length_pos.le]
    have hi := i.length_pos
    have hc := i.coupling_pos
    field_simp
    ring

variable {u : ℝ}
theorem small : ∀ᶠ i in Cutoff.approach u, i.ε * a < 1 := by
  have he := (Cutoff.tendsto_iff.mp (tendsto_id (x := Cutoff.approach u))).1
  have ht := he.mul_const a
  rw [zero_mul] at ht
  exact ht.eventually (gt_mem_nhds zero_lt_one)

theorem ratio :
    Tendsto (fun i => (change ha i).length / i.length) (Cutoff.approach u) (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ)) (f := Cutoff.approach u)).sub
    (tendsto_const_nhds (x := Real.log a) |>.div_atTop Cutoff.length_tendsto)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [small (a := a)] with i hi
  rw [(change_spec ha i hi).2.2.1,sub_div,div_self i.length_pos.ne']

theorem tuned : Tendsto (change ha) (Cutoff.approach u) (Cutoff.approach (u + Real.log a)) := by
  obtain ⟨he,hu⟩ := Cutoff.tendsto_iff.mp (tendsto_id (x := Cutoff.approach u))
  apply Cutoff.tendsto_iff.mpr
  constructor
  · have ht := he.mul_const a
    rw [zero_mul] at ht
    exact ht.congr' ((small (a := a)).mono fun i hi => (change_spec ha i hi).1.symm)
  · have ht := hu.sub (((ratio (u := u) ha).log one_ne_zero).const_mul ((21:ℝ)/32))
    rw [Real.log_one,mul_zero,sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [small (a := a)] with i hi
    rw [Real.log_div (change ha i).length_pos.ne' i.length_pos.ne']
    simp only [Cutoff.error,id_eq,
      (change_spec ha i hi).2.2.2,(change_spec ha i hi).2.2.1]
    ring

theorem dilation {ν ρ : ℝ → Law}
    (hν : WindowLimit (scaled φ ha) W u ν)
    (hρ : WindowLimit φ W (u + Real.log a) ρ) : ν = ρ := by
  funext m
  let ψ := scaled φ ha
  let z : Cutoff × ℝ → Cutoff × ℝ := fun p => (change ha p.1,p.2)
  let l := window ψ W u (𝓝 m)
  obtain ⟨hc,hm⟩ := (window_spec ψ W).mp (tendsto_id (x := l))
  have hl : ∀ᶠ p in l, physicalLaw ψ W p.1 = physicalLaw φ W (change ha p.1) := by
    filter_upwards [hc.eventually (small (a := a))] with p hp
    obtain ⟨he,hg,_⟩ := change_spec ha p.1 hp
    exact scaled_physical ha φ W he hg.symm
  have hz : Tendsto z l (window φ W (u + Real.log a) (𝓝 m)) := by
    apply (window_spec φ W).mpr
    refine ⟨(tuned ha).comp hc,?_⟩
    have ht := (((ratio ha).comp hc).rpow_const (p := (1:ℝ)/4) (Or.inl one_ne_zero)).mul hm
    rw [Real.one_rpow,one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hl] with p hp
    change ((change ha p.1).length / p.1.length) ^ ((1:ℝ)/4) *
      displacement ψ W p.1 p.2 = displacement φ W (change ha p.1) p.2
    rw [displacement,displacement,referenceMass,referenceMass,hp,
      Real.div_rpow (change ha p.1).length_pos.le p.1.length_pos.le,← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos p.1.length_pos _).ne']
  have ht : Tendsto (actual ψ W) l (𝓝 (ρ m)) :=
    ((hρ.weak m).comp hz).congr' (hl.mono (fun p hp => congrFun hp.symm p.2))
  exact tendsto_nhds_unique (hν.weak m) ht

end Critical.Shape

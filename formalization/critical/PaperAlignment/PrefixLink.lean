import PaperAlignment.PrefixGeometry
import PaperAlignment.PrefixTransport
import PaperAlignment.PrefixStart
import PaperAlignment.PrefixAnchor
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! Enter the final bounded part of the mesh from the larger smoothing
estimate, or from the initial field if that comes later. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source
open Scan Force
variable {σ : ℝ}

theorem anchor_control (hp : PeelControl W φ q m L B J rates e) (hz : e.z ≤ 1) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Arc.Band (supply P) (peeling x) (Real.exp x) (courseField a j x) N (roughThreshold e.f N 4) H := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  obtain ⟨H,hH,hh⟩ := Arc.anchor_window (μ := supply P) e.strength e.top (half_pos e.rate) hA hb
  refine ⟨H,hH,?_⟩
  filter_upwards [h,h',hg,hp K hK,eventually_ge_atTop (1:ℝ),
    (tendsto_roughThreshold_atTop_zero e.f 4).eventually (gt_mem_nhds e.top)]
      with N hm hm' hn he hN hsmall a ha hr g cost j hj x hx hcap hpr
  obtain ⟨_,pt⟩ := he a ha hr j hj x hx hcap hpr
  obtain ⟨hu,hmeas,hk⟩ := hm ha hr hj hx
  have h₀ := hk (Force.peeling x) (by unfold radiusTime; ring)
  have h₁ := (hm' ha hr hj hx).2.2 (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
  have hw := Real.exp_pos x
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  rw [PeelPoints,ha] at pt
  exact hh (peeling x) hN hw hsmall.le hmeas h₀ (hn hw hu (peeling x) hz h₀ hmo pt)

private theorem before_cap {A g y x : ℝ} {i j : ℕ} (h : nearCap a P A g j x)
    (hi : i ≤ j) (hy : y ∈ a.r.arc i) (hle : y ≤ x) : nearCap a P A g i y := by
  rcases hi.eq_or_lt with rfl|hi
  · rcases hle.eq_or_lt with rfl|hle
    · exact h
    exact ⟨h.1,fun t ht he => h.2.1 t ht (he.trans hle),
      (h.2.1 y hy hle).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  exact ⟨fun l hl => h.1 l (hl.trans hi),fun t ht _ => h.1 i hi t ht,
    (h.1 i hi y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

private theorem substitute_time {t s w N A C : ℝ} {hs : 0 < s} {ht : 0 < t}
    {V : Space Ω → UnitTorusOperator} (he : t = s)
    (h : Arc.Band (supply P) hs w V N A C) :
    Arc.Band (supply P) ht w V N A C := by subst s; exact h

theorem heat_link (hσ : 0 < σ) (hu : σ ≤ 1/16)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hv : MovingProbes m) :
    ∃ f : ℝ, 0 < f ∧ ∀ {rates : Contact.Rates} {e : TailRange},
      PeelControl W φ q m L B J rates e → e.f = f → e.z ≤ 1 →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Arc.Band (supply P) (mul_pos hσ (sq_pos_of_pos (Real.exp_pos x))) (Real.exp x)
          (courseField a j x) N (roughThreshold 1 N 4/8) D := by
  obtain ⟨C,D,hC,hD,h⟩ := transport_thermal hσ W φ m L B J hm hv
  obtain ⟨F,hF,h₀⟩ := start_thermal hσ W φ m L B J hv
  let k := ⌈Mesh.heatLag σ/Mesh.heatStride q.setup⌉₊+2
  let S := C*(8*C)^k
  have hc := zero_lt_one.trans_le hC
  have hs : 0 < S := by unfold S; positivity
  refine ⟨1/(8*S),by positivity,?_⟩
  intro rates e hp hf hz
  obtain ⟨H,hH,he⟩ := anchor_control hp hz
  let E := D+F+H
  have hE : 0 < E := by unfold E; positivity
  refine ⟨S*E,by positivity,?_⟩
  filter_upwards [h,h₀,he,eventually_ge_atTop (1:ℝ)] with N hm hinit ha hn a heq hr g A j hj x hx hcap hpr
  obtain ⟨i,y,hij,hy,hyx,hcount,hup,hcase⟩ := a.r.heatAnchor hσ hu hj hx
  have ht := mul_pos hσ (sq_pos_of_pos (Real.exp_pos x))
  have hN := zero_lt_one.trans_le hn
  have hth := threshold e.strength hn
  have hV : Arc.Band (supply P) ht (Real.exp y) (courseField a i y) N (roughThreshold e.f N 4) E := by
    rcases hcase with ⟨rfl,rfl⟩|he'
    · have hlow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr hyx) 2) hσ.le
      exact (hinit heq hr ht hlow hup).mono (Real.exp_pos _) hN le_rfl hF hth.le
        (by unfold E; linarith)
    have h₁ := ha heq hr i (hij.trans hj) y hy (before_cap hcap hij hy hyx)
      (fun l hl => hpr l (hl.trans_le hij))
    exact substitute_time he' (h₁.mono (Real.exp_pos _) hN hth.le hH le_rfl
      (by unfold E; linarith))
  have hb := hm heq hr hij hj hpr hy hx hyx ht le_rfl hup hth.le hE
    (by unfold E; linarith) hV
  let R := C*(8*C)^(j-i)
  have hR : R ≤ S := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ 8*C) hcount) hc.le
  have hR' : 0 < R := by unfold R; positivity
  refine hb.mono (Real.exp_pos _) hN (mul_pos hR' hth).le (mul_pos hR' hE)
    ((mul_le_mul_of_nonneg_right hR hth.le).trans_eq ?_)
    (mul_le_mul_of_nonneg_right hR hE.le)
  unfold roughThreshold
  rw [hf]
  field_simp
  ac_rfl

end PointCut
end Critical.Shield.Method

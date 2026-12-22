import Critical.TransitShiftedMass
import Critical.TransitScaleGap

/-! A match at the upper scale controls the difference of the two lower
readings while the stopped displacement is still in the open band. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGateMassGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}




variable {q φ W d B s m} {k j : ℕ}

private theorem radius_cost {β : ℝ} (hb : 0 < β) (hu : β ≤ 1/100000000) :
    2*(2/β)^(1/4:ℝ)*Real.sqrt (β/2) ≤ 1/2 := by
  have he : ((2/β)^(1/4:ℝ))^4 = 2/β := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2/β)]
    norm_num
  have he' : (Real.sqrt (β/2))^4 = (β/2)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,he,he']
  have hh : (2:ℝ)^4*(2/β)*(β/2)^2 = 8*β := by field_simp;ring
  rw [hh]
  linarith only [hu]

theorem ShiftedMass.lower {i : Cutoff} {x : ℝ}
    (h : q.ShiftedMass φ W d B s m J A i x j)
    (hseg : q.EndSegments φ W d B s m J A j)
    (hj : 1 ≤ scale j) (hη : 0 < q.η) (hu : d.s.β ≤ 1/100000000)
    (hε : Real.exp (-(8*(2*q.massRate))*scale j) ≤ 1/4)
    (hc : q.ShortClock (q.point (j+1) (q.record i x (j+1))))
    (hgap : |q.localMean φ W d B s m (j+1) (q.record i x (j+1)) -
        q.localMean φ W d B s m (j+1) (q.record i (q.plan i).base (j+1))| ≤
          Real.sqrt (d.s.β/2)/2)
    (hz : let y := q.point (j+1) (q.record i x (j+1))
      |q.localMean φ W d B s m j (q.record i x j) -
        q.physicalMean φ W d B s m (q.radialChoice d B s) j y.i y.G y.c| ≤
          Real.exp (-(8*(2*q.massRate))*scale j)) :
    let p := q.record i (q.plan i).base
    let z := q.record i x
    let y := q.point (j+1) (z (j+1))
    let c := q.align φ W d B s m (j+1) (p (j+1)) (z (j+1))
    q.HeldMeans φ W d B s m y c j (p j) (z j) (scale j) ∧
      |q.localMean φ W d B s m j (z j) - q.localMean φ W d B s m j (p j)| ≤ 1 := by
  intro p z y c
  let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l y.i y.G
  obtain ⟨a,ha,hsame,heq,hup,hlo,hbase⟩ := h
  have hn := scale_pos (j+1)
  have hl := hseg j le_rfl y (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) a ha hc hlo
  have hk := hseg (j+1) (Nat.le_succ j) y le_rfl (by linarith only [hn]) a ha hc hup
  have hα : 1/4*scale j^(-q.η) ≤ 1/2 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hη.le)]
  have he' : c = a := q.align_segment φ W d B s m hsame ha heq hk hα
  refine ⟨by rw [he']; exact ⟨hbase,hz⟩,?_⟩
  have hr := mul_pos s.beta hn
  have hw : 1 ≤ (scale (j+1)/(d.s.β*scale (j+1)))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ hr,one_mul]
    exact mul_le_of_le_one_left hn.le s.short
  have hd : |a-y.c| ≤ Real.sqrt (d.s.β/2) := by
    apply hk.displacement hr hn hα
    change |F (j+1) y.c - F (j+1) a| ≤ _
    change F (j+1) a = q.localMean φ W d B s m (j+1) (p (j+1)) at heq
    rw [heq]
    exact hgap.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hw) (by norm_num))
  rw [abs_sub_comm] at hd
  have hm : |F j a - F j y.c| ≤ 1/2 :=
    (hl.close_value s.beta (scale_pos j) hn (by rw [scale_succ,mul_comm])
      (by linarith only [hα])).trans ((mul_le_mul_of_nonneg_left hd
        (by have := s.beta;positivity)).trans (radius_cost s.beta hu))
  rw [abs_sub_comm] at hm
  let X := q.localMean φ W d B s m j (z j)
  let Y := q.localMean φ W d B s m j (p j)
  have hx : |X-F j y.c| ≤ 1/4 := hz.trans hε
  have hy : |F j a-Y| ≤ 1/4 := (abs_sub_comm _ _).le.trans (hbase.trans hε)
  exact (abs_sub_le X (F j y.c) Y).trans ((add_le_add hx
    ((abs_sub_le _ (F j a) _).trans (add_le_add hm hy))).trans (by norm_num))

end Critical.Trajectory.Chart

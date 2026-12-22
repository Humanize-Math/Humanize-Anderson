import Critical.TransitEndSegment

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndMatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem EndSegments.align (h : q.EndSegments φ W d B s m J A j)
    (hj : 1 ≤ scale j) (hη : 0 < q.η) (hk : j ≤ k) (p z : Record.Box) {t : ℝ}
    (ht : 0 ≤ t) (hb : |(q.point k z).c|+t ≤ q.L*Real.exp (2*scale k))
    (hclock : q.ShortClock (q.point k z))
    (hs : q.FitInterval φ W d B s m J A k p z t k)
    (hdiff : |q.localMean φ W d B s m k z-q.localMean φ W d B s m k p| ≤ t/2) :
    let r := q.point k z
    let y := q.align φ W d B s m k p z
    |y-r.c| ≤ t ∧ q.physicalMean φ W d B s m (q.radialChoice d B s) k r.i r.G y =
      q.localMean φ W d B s m k p := by
  intro r y
  let F := q.alongMean φ W d B s m k z
  let target := q.localMean φ W d B s m k p
  let α := (1:ℝ)/4*(scale j)^(-q.η)
  have hα : α ≤ 1/2 := by
    have hu := Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hη.le)
    dsimp only [α]
    linarith only [hu]
  have hk₀ := scale_pos k
  have hr := mul_pos s.beta hk₀
  have hw : 1 ≤ (scale k/(d.s.β*scale k))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ hr,one_mul]
    exact mul_le_of_le_one_left hk₀.le s.short
  have hh : |F r.c-target| ≤ (scale k/(d.s.β*scale k))^(1/4:ℝ)*t/2 :=
    hdiff.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left ht hw) (by norm_num))
  have deriv {x : ℝ} (hx : |x| ≤ q.L*Real.exp (2*scale k))
      (hs' : q.SafeMasses φ W d B s m J A r k (uIoo x r.c)) :
      MassSlope F (d.s.β*scale k) (scale k) α x r.c :=
    h k hk r le_rfl (by linarith only [hk₀]) x hx hclock hs'
  by_cases hsame : q.Same k p z
  · have hey : y = (q.point k p).c := q.align_same φ W d B s m k p z hsame.1 hsame.2
    have hm : F y = target := by
      change q.physicalMean φ W d B s m (q.radialChoice d B s) k
        (q.point k z).i (q.point k z).G y = _
      rw [hey,← hsame.1,← hsame.2]
      rfl
    refine ⟨?_,hm⟩
    apply (deriv (x := y) (q.align_bound φ W d B s m k p z) (by rw [hey]; exact hs.1 hsame)).displacement
      hr hk₀ hα
    rw [hm]
    exact hh
  have hb₁ : |r.c-t| ≤ q.L*Real.exp (2*scale k) :=
    (abs_sub _ _).trans (by rwa [abs_of_nonneg ht])
  have hb₂ : |r.c+t| ≤ q.L*Real.exp (2*scale k) :=
    (abs_add_le _ _).trans (by rwa [abs_of_nonneg ht])
  have active {x : ℝ} (hx : |x-r.c| ≤ t) : q.SafeMasses φ W d B s m J A r k (uIoo x r.c) :=
    ⟨fun c hc => (hs.2 hsame).1 c (within_radius hx hc),
      fun c hc => (hs.2 hsame).2 c (within_radius hx hc)⟩
  have hey : y = Match.shoot F (q.L*Real.exp (2*scale k)) target r.c := by
    unfold y Chart.align
    rw [if_neg hsame]
  rw [hey]
  exact Match.seek hr hk₀ hα ht hb hh
    (deriv hb₁ (active (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht])))
    (deriv hb₂ (active (by rw [add_sub_cancel_left,abs_of_nonneg ht])))

theorem EndSegments.pair (h : q.EndSegments φ W d B s m J A j)
    (hj : 1 ≤ scale j) (hη : 0 < q.η) (p z : Record.Box)
    (hc : q.ShortClock (q.point (j+1) z))
    (hf : q.FitPair φ W d B s m J A j p z) :
    let r := q.point (j+1) z
    let y := q.align φ W d B s m (j+1) p z
    let F (k : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) k r.i r.G
    MassSlope (F j) (d.s.β*scale j) (scale (j+1)) (7/7*scale j^(-q.η)) y r.c ∧
    F (j+1) y = q.localMean φ W d B s m (j+1) p ∧
    q.ReturnLine φ W d B s m j (j+1) p z (F (j+1)) (scale (j+1)) y r.c 7 := by
  intro r y F
  obtain ⟨t,ht,hu,hv,hh,hh'⟩ := hf
  obtain ⟨hw,he⟩ := h.align hj hη (Nat.le_succ j) p z ht hu hc hh hv
  have hn := scale_pos (j+1)
  have h₀ := q.align_bound φ W d B s m (j+1) p z
  have hl := h j le_rfl r (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) y h₀ hc
    (hh'.short φ W hw)
  have hk := h (j+1) (Nat.le_succ j) r le_rfl (by linarith only [hn]) y h₀ hc
    (hh.short φ W hw)
  refine ⟨broaden hl (mul_pos s.beta (scale_pos j)) hn (scale_pos j),he,
    broaden hk (mul_pos s.beta hn) hn (scale_pos j),?_,?_⟩
  · change |q.localMean φ W d B s m (j+1) p-F (j+1) y| ≤ _
    rw [← he,sub_self,abs_zero]
    exact (Real.exp_pos _).le
  change |F (j+1) r.c - F (j+1) r.c| ≤ _
  rw [sub_self,abs_zero]
  exact (Real.exp_pos _).le

end Critical.Trajectory.Chart


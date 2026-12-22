import Critical.TransitVary

/-! No assumption on displaced meshes. A Gaussian change of measure
at the original point gives the prefix inequalities throughout the
mass interval, at either of the two observation times. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitNearbyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


variable {R H : ℝ} {e : TailRange} {rates : FirstContact.Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem started_segment
    (data : Tilt.Data W φ m q.L B J A rates e H) (hL : 2 ≤ q.L) (hj : 1 ≤ J)
    (hr : 0 < R) (hJ : Half.threshold φ q.L B R < J-1) (ha : 4*R < A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) :
    ∀ᶠ j in atTop, ∀ {N : ℝ} (p : Record.Point N q.L), scale j ≤ N → N ≤ 2*scale j →
      q.ShortClock p → q.Started φ W d B s m R p j →
      |p.c|+1 ≤ q.L*Real.exp (2*N) ∧
      ∀ k, j ≤ k → scale k ≤ N → ∀ D : Set ℝ,
      (∀ x ∈ D, |x-p.c| ≤ Real.sqrt (d.s.β/2)) → q.SafeMasses φ W d B s m J A p k D := by
  obtain ⟨U,hu⟩ := hs s
  obtain ⟨T,ht⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  have he : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  have hw : Real.sqrt (d.s.β/2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith only [s.short])
  have htend : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1/2:ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have he' := (tendsto_const_nhds (x := (1:ℝ))).div_atTop htend
  obtain ⟨Z,hz⟩ := eventually_atTop.mp ((q.started_room φ W d B s m data hL hj hr hJ).and
    ((data.compare (by linarith only [hr,ha]) ha).and
      (he'.eventually (ge_mem_nhds (lt_min he (show (0:ℝ) < 1/16 by norm_num))))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop U),
    scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop Z)] with j h₁ h₂ h₃
  intro N p hN hm hc ho
  obtain ⟨h₀,hc',hv⟩ := hz N (h₃.trans hN)
  obtain ⟨hl,hd,hb⟩ := h₀ p j hm hc ho
  refine ⟨hl,?_⟩
  intro k hk hk' D hD
  refine ⟨fun x hx => hd x ((hD x hx).trans hw),?_⟩
  intro x hx hn r
  have hh := scale_mono hk
  have hlo := hk'.trans p.size.length.ge
  have hhi := p.size.length.le.trans (hm.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
  have hh' := (hu _ (h₁.trans hh) p.i hlo hhi p.size.strength).1
  have hp := Seed.recorded_principal p (fun i j => (hc.1 i j).trans (le_min_iff.mp hv).2)
  have h₄ := hc' p r hh' (ht _ (h₂.trans hh) p.i hlo) hp
    (by rw [p.size.length]; exact hc.2.trans (le_min_iff.mp hv).1)
    (by rw [p.size.length]; exact hc.1) (hd p.c (by simp))
  unfold Tilt.course at h₄
  rw [p.size.length] at h₄
  have hx' := (hD x hx).trans hw
  have hmass : |x| ≤ q.L*Real.exp (2*N) := by
    have hu' := abs_sub_le x p.c 0
    rw [sub_zero,sub_zero] at hu'
    linarith only [hl,hx',hu']
  exact (h₄ (hb k hk hn r) x hmass (by rw [abs_sub_comm]; exact hD x hx)
    (hd x hx')).1

end Critical.Trajectory.Chart

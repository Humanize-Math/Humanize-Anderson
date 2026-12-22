import Critical.AlarmBridgeSweep
import Critical.AlarmBridgeSigned
import Critical.StripMass

/-! Initial mass signs are inherited by the physical sweep, without
a sign hypothesis at the stopping time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 125000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {A R l r σ : ℝ} {f : ℝ × ℝ → State}

private theorem signed_course {p : Record.Point N 2} {i : Cutoff}
    {r : Mesh q.setup N (micro (2+1) B i)}
    {a : Course (Space Ω) m} (hs : Along.At W φ m r p a) (hR : 0 < R)
    (he : 2*(φ.radius+3) < Real.exp N) (hu : |σ| = 1)
    (hd : σ * (-(p.c-1)) = |p.c-1|)
    (hm : massPrice φ B R*p.g^2/p.i.ε^2 < |p.c-1|) :
    5*R < σ * (heightAt a P 0 (r.logPoint 0) / a.i.variance) := by
  rw [← hs.same.2.1]
  obtain ⟨_,v,h,_,_,ht,hp,hd',rfl⟩ := hs
  have h' : 2*(φ.radius+3) < Real.exp p.i.length := by rw [p.size.length]; exact he
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at h'
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive h'
  by_contra! hle
  change σ * (heightAt (course W φ q m p v h p.c) P 0 (v.logPoint 0) / p.g^2) ≤ 5*R at hle
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos p.g_positive)] at hle
  have hi : σ * m.track W φ q p v h 0 (v.logPoint 0) ≤ 5*R*p.g^2 := by
    let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    rw [m.track_supply W φ q p v h ht hp hd' ξ (Nat.zero_le _) (v.arc_left 0)]
    exact hle
  exact (not_le.mpr hm) (m.signed_recover_mass W φ q p v h ht hp hd' hD hu hd
    (mul_nonneg (by norm_num) hR.le) hi)

theorem signed_entry (hR : 0 < R) (hx : Trajectory.Body.Safe β J N x)
    (he : 2*(φ.radius+3) < Real.exp N) (hu : |σ| = 1)
    (hd : σ * (-(x.1-1)) = |x.1-1|)
    (hm : massPrice φ B R*x.2.1^2/(Real.exp (-N))^2 < |x.1-1|) :
    5*R < σ * (heightAt (s.sample x) P 0 (s.grid.logPoint 0) / (s.sample x).i.variance) := by
  obtain ⟨hc,hg,_⟩ := values s.pos x hx.toInside
  exact signed_course (s.at_body hx) hR he hu (by rwa [hc]) (by rwa [hc,hg,record_scale])

namespace Ridge
variable {s} (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))

theorem edge (he : 2*(φ.radius+3) < Real.exp N)
    {z : ℝ × ℝ} (hz : z ∈ Rect l r) (hu : |σ| = 1)
    (hd : σ * (-((f z).1-1)) = |(f z).1-1|)
    (hm : massPrice φ B R*(f z).2.1^2/(Real.exp (-N))^2 < |(f z).1-1|) :
    (h.sweep hf hs).Edge z σ := by
  let p := h.sweep hf hs
  obtain ⟨v⟩ := p.radial z hz p.first p.start.1 (p.start.2 (p.stops z hz))
  refine ⟨v,v.cost.trans_lt ?_⟩
  have h0 : s.faces.index (s.faces.r 0) = 0 := by
    simpa only [Nat.cast_zero,add_zero] using s.faces.index_eq (Nat.zero_le s.faces.k)
      (left_mem_Icc.mpr (s.faces.ordered (Nat.zero_le _)))
  change R/10 < σ * (heightAt (s.sample (f z)) P (s.faces.index (s.faces.r 0))
    (s.faces.time (s.faces.r 0)) / (s.sample (f z)).i.variance)
  rw [h0,s.faces.time_first]
  exact lt_trans (by linarith only [h.positive]) (s.signed_entry h.positive (hs _ hz) he hu hd hm)

theorem at_zero {t c : ℝ} (hmem : (t,c) ∈ Rect l r) (hz : Secant.Mass.Reaches (h.sweep hf hs) t c) :
    Through (s.sample (f (t,c))) P (-β*N) R ∧
    heightAt (s.sample (f (t,c))) P s.grid.k (s.grid.logPoint s.grid.k) = 0 := by
  let z := (t,c)
  have he (i : ℕ) (hi : i ≤ s.faces.k) (y : ℝ) (hy : y ∈ s.faces.arc i) :
      |heightAt (s.sample (f z)) P i y| < 5*R*(s.sample (f z)).i.variance := by
    have hh := hz.2.2 _ (s.faces.mem hi hy)
    change |s.faces.read (fun v => heightAt (s.sample (f v)) P) (z,y+i)| < _ at hh
    rwa [s.faces.read_eq z _ hi hy] at hh
  refine ⟨?_,?_⟩
  · intro i hi y hy _
    have hd := dimensions s (hs _ hmem)
    rw [hd.1] at hi
    rw [Mesh.arc,hd.2] at hy
    exact (he i hi y hy).le
  have ht := hz.2.1
  change s.faces.read (fun v => heightAt (s.sample (f v)) P) (z,s.faces.r s.faces.k+s.faces.k) = 0 at ht
  rw [s.faces.read_eq z _ le_rfl (left_mem_Icc.mpr (s.faces.ordered (Nat.le_succ _)))] at ht
  exact ht

end Ridge
end Gauge
end Critical.Shield.Method.Vary


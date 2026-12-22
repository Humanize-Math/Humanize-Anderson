import Critical.TransitPairPrice

/-! Continuation on a mass fibre. Both physical horizons are safe
throughout the interval determined by the two stopped endpoint tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitPairBetweenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 780000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {y : Record.Box} {a c R : ℝ} {D : Set ℝ} {F : ℝ → ℝ}

theorem pair_between
    (box : PairBox W φ m B J R j (y.point (j+1) 2 (by norm_num)))
    (hw : GateWindow W φ m B J (2*R) (scale j))
    (hk : GateLinks W φ m B (scale (j+1)))
    (hr : 80 ≤ R) (hN : 1 ≤ scale j)
    (hn : 1/Real.sqrt (scale (j+1)) ≤ 2*(d.s.β/2)/1000)
    (hseg : (p.installed f A z J).EndSegments φ W d B s m J (4*(2*R)) j)
    (hc : (p.installed f A z J).ShortClock (y.point (j+1) 2 (by norm_num)))
    (h₁ : LiftPoint W φ m B R j (y.point (j+1) 2 (by norm_num)) a)
    (h₂ : LiftPoint W φ m B R j (y.point (j+1) 2 (by norm_num)) c) :
    let v := p.installed f A z J
    ∀ l, j ≤ l → v.SafeMasses φ W d B s m J (4*(2*R)) (v.point (j+1) y) l (uIoo a c) := by
  intro v
  let w := v.point (j+1) y
  have hm (t : ℝ) (ht : t ∈ uIcc a c) : |t| ≤ 2*Real.exp (2*scale (j+1)) :=
    abs_le.mpr ⟨(le_min (abs_le.mp h₁.1).1 (abs_le.mp h₂.1).1).trans ht.1,
      ht.2.trans (max_le (abs_le.mp h₁.1).2 (abs_le.mp h₂.1).2)⟩
  have ht (t : ℝ) (h : t ∈ uIcc a c) : |t-1| < J*w.g^2/w.i.ε^2 :=
    massFibre_between (box.start a h₁).1 (box.start c h₂).1 h
  have hs (t : ℝ) (h : t ∈ uIcc a c) :
      Trajectory.Body.Safe (d.s.β/2) J (scale (j+1)) (massFibre (j+1) y t) :=
    massFibre_safe y (by norm_num) rfl t (hm t h) hn hc.1 hc.2 (ht t h)
  have hl := scale_mono (Nat.le_succ j)
  have hl' : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  let g := (hw.have_gauges _ hl).some
  obtain ⟨F,hF,hcut⟩ := hw.signals (by linarith only [hr]) hl hl' g
    ⟨a,left_mem_uIcc⟩ (massFibre_cont _ _).continuousOn hs
  have hleft := box.small hw hr hN (hs _ left_mem_uIcc) (hcut _ left_mem_uIcc) h₁
  have hright := box.small hw hr hN (hs _ right_mem_uIcc) (hcut _ right_mem_uIcc) h₂
  have hsub {D : Set ℝ} (he : D ⊆ uIcc a c)
      (hu : ∀ t ∈ D, |F t| ≤ 2*R) (l : ℕ) (hl : j ≤ l) :
      v.SafeMasses φ W d B s m J (4*(2*R)) w l D :=
    p.pair_safe f A z hw g (fun t h => hm t (he h)) (fun t h => ht t (he h))
      (fun t h => hs t (he h)) (fun t h => hcut t (he h)) hu l hl
  let G := fun t => Real.exp (-d.s.β*scale j)^2 *
    v.physicalMean φ W d B s m (v.radialChoice d B s) j w.i w.G t / w.i.variance
  have hband : ∀ t ∈ uIcc a c, |F t| ≤ 2*R := by
    refine band_between_margin (G := G) hF (by linarith only [hr]) ?_ ?_ hleft hright
    · intro t h hu
      exact p.pair_price f A z box hw hk g (hm _ h) (ht _ h) (hs _ h) (hcut _ h) hu
    intro l r he ho hu
    have hr' := hm r (he (right_mem_Icc.mpr ho))
    let w' : Record.Point (scale (j+1)) 2 := { w with c := r, mass := hr' }
    have hd : uIoo l r ⊆ Icc l r := by rw [uIoo_of_le ho]; exact Ioo_subset_Icc_self
    have hsl := hseg j le_rfl w' hl hl' l (hm _ (he (left_mem_Icc.mpr ho))) hc
      (hsub (hd.trans he) (fun t h => hu t (hd h)) _ le_rfl)
    have hη : 0 < v.η := z.pos
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hη.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hsl.falls (mul_pos s.beta (scale_pos _)) (scale_pos _) (by linarith only [hp]) ho)
      (sq_nonneg _)) w.i.variance_pos.le
  exact hsub (uIoo_subset_uIcc a c) (fun t h => hband t (uIoo_subset_uIcc a c h))

end Batch
end Critical.Shield.Method.Vary

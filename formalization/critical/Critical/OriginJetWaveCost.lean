import Critical.OriginJetPlate
import Critical.OriginJetTail

/-! Uniform integrated price of the differentiated wave on the good
set, with the full Gaussian contraction subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

namespace Shot
theorem Paid.raise {Z : Type} [MeasurableSpace Z] {μ : ProbabilityMeasure Z}
    {X : Z → ℝ} (h : Paid μ X C) (h' : C ≤ M) :
    Paid μ X M := by
  obtain ⟨f,hi,hb,hh⟩ := h
  exact ⟨f,hi,hb.trans h',hh⟩

theorem short_exp {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → Scale (root N) (-200) (Real.exp (-b*A)) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) b hb
  filter_upwards [grows.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds zero_lt_one)] with N h₁ hn h₂
  intro A ha
  rw [Real.rpow_natCast] at h₂
  refine Scale.weak (k:=200) h₁ (Real.exp_pos _).le ?_
  rw [show (200:ℕ) = 100*2 by decide,pow_mul,hundred hn,mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hb.le))) (sq_nonneg _)).trans h₂

end Shot

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

theorem jet_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (tailField ψ (Seed.copy W 0) h.data.i h.data.g D) (Real.exp (-4*A)) := by
  obtain ⟨D,hD,ht⟩ := tail_integrated ψ (Seed.copy W 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (16416:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (2*(ψ.radius+3))] with N hn hd hk
  intro A θ s w h hw p
  have hl := p.low.trans hw.1
  have he : N ≤ h.data.i.length := hl.trans (record_length h.pos w.2.1).ge
  have hu := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi := Charge.point_clear ψ (hk.trans hl) h.data
  have hr := ht (p.positive.le.trans he) (hn.trans hu) hi h.data.g_positive
    (h.plate_strength hw p).2.2
  refine hr.raise ?_
  rw [← mul_one_div,Seed.inv_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd.trans hu)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ha : A ≤ h.data.i.length := hw.1.trans (record_length h.pos w.2.1).ge
  linarith only [ha,s.pos]

theorem wave_averaged (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 → ∀ k, squareSum (periodicFrequency 1 k) ≤ 128 →
    Paid (ν₁) (shortDelta k (h.safe j) (bornWave a φ (Seed.copy W 0) h.data.i h.data.g)
      (liftOp a) (freeNoise ψ (Seed.copy W 0) h.data.i h.data.g))
      ((root N)^(-105:ℤ)) := by
  obtain ⟨D,hD,ht⟩ := jet_tail W φ ψ m B J
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (shifted_checks W φ m B hb)
  filter_upwards [ht,eventually_ge_atTop N₀,short_exp (b:=4) (by norm_num),
    short_exp zero_lt_one,grows.eventually (eventually_ge_atTop D),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    grows.eventually (eventually_ge_atTop (waveFactor φ)),
    grows.eventually (eventually_ge_atTop (doubleFactor φ)),
    grows.eventually (eventually_ge_atTop (Real.sqrt (noiseCost ψ))),
    grows.eventually (eventually_ge_atTop (Real.sqrt (energyPrice ψ))),
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*(ψ.radius+3))]
    with N hR hN h₄ h₁ hd hx hx' hJ hp hv hv' hψ hψ' hφ hψ₀
  intro A θ s w h hw p j hj y hy ha hs a he k hk
  obtain ⟨hl,hu,hp',hu',hg,hm⟩ := h.plate_physical hw p hx hx' hJ hp he
  obtain ⟨hq,hq',-⟩ := h.plate_strength hw p
  have hc := (h₀ A (hN.trans p.low) h hw.1 hq hq' hj.le hy ha hl hu).2
  have hd' : Scale (root N) 1 D := Scale.fixed (by linarith only [hx]) hD.le hd
  have ht := a.positive
  have hσ := h₁ p.low
  rw [neg_mul,one_mul] at hσ
  have hz := field_size ht hx hd' hp' hu' hg hm hv hv' hψ hψ' (h₄ p.low)
    (hσ.shrink measureReal_nonneg hs)
  have heps := h.data.i.positive
  have hi := Charge.point_clear φ (hφ.trans (p.low.trans hw.1)) h.data
  have hi' := Charge.point_clear ψ (hψ₀.trans (p.low.trans hw.1)) h.data
  have hr := tail_excess ψ (Seed.copy W 0) hg.nn (hR h hw p)
  have hf := hp'.nn
  refine Paid.raise ?_ hz.le
  refine jet_paid a h.cube rfl (by linarith only [hi,heps]) (by linarith only [hi',heps])
    hk hc rfl le_rfl (by positivity) (h.green_shifts hj hy) ?_ (by positivity)
    hr (h.safe_meas hj.le)
  intro z
  exact (norm_mul_le _ _).trans (mul_le_mul (h.green_shifts hj hy k hk z).zero
    (h.bare_smooth hj hy k hk z).zero (norm_nonneg _) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary

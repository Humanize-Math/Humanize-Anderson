import Critical.LoopAsymptotic
import Critical.PivotMicroscopic
import PaperAlignment.CommonPhiDirection
import PaperAlignment.CommonPrescribedSite

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiShotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

open Tangent.Match Lifts Tangent.Radii
variable {i : Cutoff} {C θ : ℝ} {T : Readings MatrixData}

theorem phi_lead (h : matrixCube Gₐ (1/128)) : |coefficient Gₐ| ≤ 2 := by
  let V : KineticMatrix := Gₐ - 1
  have hv : ∀ a b, |V a b| ≤ 1/128 := h
  have hd := TwoLoop.Endpoint.sqrt_det_remainder (V:=V) (by norm_num) (by norm_num) hv
  rw [show 1 + V = Gₐ by unfold V; abel] at hd
  have htr : |V.trace| ≤ 4*(1/128) := by
    rw [Matrix.trace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j _ => hv j j)).trans_eq ?_)
    norm_num
  have hl : 3/4 ≤ Real.sqrt Gₐ.det := by linarith only [abs_le.mp hd,abs_le.mp htr]
  obtain ⟨hp,hu⟩ := TwoLoop.Return.d₀_range
  have hs : 0 < Real.sqrt Gₐ.det := by linarith only [hl]
  rw [coefficient,abs_div,abs_of_pos hp,abs_of_pos hs,div_le_iff₀ hs]
  linarith only [hl,hu]

theorem AnchorSite.coupling_bound (p : AnchorSite a i x Gₐ) : x.2.1^2 * n ≤ 64 := by
  have h := p.interior.strength.2.trans_le (mul_le_mul_of_nonneg_left Real.pi_le_four
    (by norm_num : (0:ℝ) ≤ 2))
  have hs := pow_le_pow_left₀ (mul_nonneg p.interior.coupling.le (Real.sqrt_nonneg _)) h.le 2
  rw [mul_pow,Real.sq_sqrt i.length_pos.le] at hs
  exact (mul_le_mul_of_nonneg_left p.length (sq_nonneg _)).trans (hs.trans (by norm_num))

/-- The only row data needed at the initial scale are the microscopic
mass and covariance expansions. Both later estimates are needed just
for matched pairs with the microscopic mass bound. -/
structure PhiRows (T : Readings MatrixData) (C d n θ L g : ℝ) : Prop where
  localRows : Leading (T.m 0) (T.b 0) C d n g (Tangent.Radii.amplitude n n θ L g)
  propagate : ∀ a b, Matched (T.m 0) (T.b 0) C d n g a b →
    |a| ≤ 2*C*Tangent.Radii.amplitude n n θ L g ^ 2 →
    ∀ (r : Regime C n θ) (u : Fit n n θ) (hg : 0 < g) (hq : g^2*n ≤ 64),
      let e := r.geometry u hg hq
      T.Initial (e.budget r.ready) e.size a b ∧ T.Iteration (e.budget r.ready) e.size a b

theorem phi_chain (hC : 2 ≤ C) (hθ : 0 < θ) (hs : θ ≤ 1/5000) :
    ∀ᶠ n in atTop, ∀ {a : Gauge W φ m B n} {i : Cutoff} {x : State}
      {Gₐ : KineticMatrix} (p : AnchorSite a i x Gₐ),
      i.length ≤ n+1 → matrixCube Gₐ (1/128) →
      ∀ {T : Readings MatrixData},
      PhiRows T C (coefficient Gₐ) n θ i.length x.2.1 →
      Chain T C (coefficient Gₐ) n θ x.2.1 := by
  have hc : 0 ≤ C := by linarith only [hC]
  have hl : Tendsto (fun u : ℝ => C*u^(-1/50:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/50)).const_mul C
  filter_upwards [Tangent.Radii.regime hc hθ hs,Tangent.Radii.fits hθ (by linarith only [hs]),
    hl.eventually (ge_mem_nhds zero_lt_one)] with n r hfit hm
  intro a i x Gₐ p hu hG T t
  have f : Fit n n θ := hfit le_rfl (by linarith only [a.pos])
  have hg := p.interior.coupling
  have hq := p.coupling_bound
  have he := t.localRows.estimates ((phi_lead hG).trans hC)
    (r.short_bound f p.length hu hq)
  have hh (A b) (h : Matched (T.m 0) (T.b 0) C (coefficient Gₐ) n x.2.1 A b) :=
    t.propagate A b h (t.localRows.localized h.slope h.mass) r f hg hq
  exact ⟨r,f,hg,hq,hm,he,fun A b h => (hh A b h).1,fun A b h => (hh A b h).2⟩

#print axioms phi_chain
end Critical.Shield.Prescribed

import Critical.TransitBoardJumpPaired
import Critical.TransitBoardJumpLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpCurveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open LinearFlow
variable {ℓ : ℕ}

namespace DeckFace

private theorem secant_error {V K S M a b c u : ℝ} (hs : 0 ≤ S) (ht : S ≤ 1) (hu : 0 < u)
    (h₁ : |(a-b)/u - M| ≤ V) (h₂ : |S*(b-c)| ≤ K*|u|) :
    |(S*a-S*c)/u - S*M| ≤ K+V := by
  have he : |S*((a-b)/u-M)| ≤ V := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans h₁
  have hh : |S*(b-c)/u| ≤ K := by
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    rwa [abs_of_pos hu] at h₂
  rw [show (S*a-S*c)/u - S*M = S*(b-c)/u + S*((a-b)/u-M) by ring]
  exact (abs_add_le _ _).trans (add_le_add hh he)

private theorem tangent_cost {f : ℝ → Input} {F : Input → ℝ} {M V : ℝ} {v : Input}
    (hl : NearLip F (f t)) (hf : HasDerivAt f v t)
    (hh : ∀ᶠ u in 𝓝[>] (0:ℝ), |(F (f t+u • v) - F (f t))/u - M| ≤ V)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t, |(F (f u)-F (f t))/(u-t) - M| ≤ ε+V := by
  obtain ⟨C,hC,S,hS,hL⟩ := hl
  have hs : Tendsto (fun u : ℝ => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,sub_self] using ((continuous_id.sub continuous_const :
        Continuous (fun u : ℝ => u-t)).tendsto t).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_pos.mpr (show t < u from hu)
  have hx : Tendsto (fun u : ℝ => f t+(u-t) • v) (𝓝[>] t) (𝓝 (f t)) := by
    simpa using (((hs.mono_right nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x:=v))).const_add (f t))
  filter_upwards [hs.eventually hh,Trajectory.tangent_error hf (show 0 < ε/C by positivity),
    (hf.continuousAt.eventually hS).filter_mono nhdsWithin_le_nhds,
    hx.eventually hS,self_mem_nhdsWithin] with u hu hu' h₁ h₂ hp
  have hp' : 0 < u-t := sub_pos.mpr hp
  have hc := (hL _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left hu' hC.le)
  rw [Real.dist_eq,← mul_assoc,mul_div_cancel₀ _ hC.ne'] at hc
  refine (abs_sub_le _ ((F (f t+(u-t) • v)-F (f t))/(u-t)) _).trans
    (add_le_add ?_ hu)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp',div_le_iff₀ hp']
  exact hc

variable {X : ℝ} (p : g.DeckFace (-N/100) ℓ) (h : g.Room w)

theorem scalar_error (b : g.ModeScale X N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input)
    (hr : (ν₀).real (h.safe ℓ)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |(p.scalarAt (w+u • v)-p.scalarAt w)/u -
      radiusTime (-N/100)*p.physicalRow h hw 0 v| ≤
      (1024/β^2)*‖kinetic v.2.1‖ + (4*Real.exp (-(9*A))) * ‖v‖ := by
  have ht := ((div_le_one q.beta).mp (Shot.scaled_time_small b)).trans q.short
  filter_upwards [p.relative_secant h b ha hw v (k:=0) (.inl rfl) hr,
    ((p.frozen_translation h v ht).and (p.secant_mean h v 0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u h₁ hh hu
  obtain ⟨h₂,h₃⟩ := hh
  rw [h₃] at h₁
  exact secant_error (Mass.pos _).le ht (show 0 < u from hu) h₁ h₂

open Tangent Tangent.Match

theorem curve_error (p : g.DeckFace (-N/100) ℓ) {x : State} (h : g.Room (-A,x,0)) (b : g.ModeScale X N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), g.Room u) (V : Tangent.Match.Velocity Lifts.MatrixData)
    (hr : (ν₀).real (h.safe g.grid.k)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {f : ℝ → State} {r : ℝ} (hx : f t = x)
    (hf : HasDerivAt (fun s => (-A,f s,(0:State))) (-(forward r x.2.1 V)) t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t, |(heightAt (g.sample (f u)) P ℓ (-N/100) -
      heightAt (g.sample (f t)) P ℓ (-N/100))/(u-t) +
      radiusTime (-N/100)*Cubic.paired ν₀ (h.records r V ℓ (-N/100)) 0| ≤
      ε + ((1024/β^2)*‖kinetic (forward r x.2.1 V).2.1‖ +
      (4*Real.exp (-(9*A))) * ‖forward r x.2.1 V‖) := by
  subst x
  let v := forward r (f t).2.1 V
  have hh := p.scalar_error h b ha hw (-v)
    ((measureReal_mono (compl_subset_compl.mpr (Shot.later_safe h p.bound))).trans hr)
  have hc := tangent_cost (f:=fun s => (-A,f s,(0:State))) (p.scalar_lipschitz hw) hf hh he
  have hd {x : State} (hh : g.Room (-A,x,0)) :
      heightAt (g.sample x) P ℓ (-N/100) = p.scalarAt (-A,x,0) := by
    rw [hh.face_height p.bound p.arc,scalarAt,funext (p.mode_eq 0 hh)]
  filter_upwards [hc,(hf.continuousAt.eventually hw).filter_mono nhdsWithin_le_nhds] with u hu hu'
  rw [hd hu',hd h,p.paired_zero h hw]
  simpa only [map_neg,mul_neg,sub_neg_eq_add,Prod.snd_neg,Prod.fst_neg,norm_neg] using hu

end DeckFace
end Gauge
end Critical.Shield.Method.Vary

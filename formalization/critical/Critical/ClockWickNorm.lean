import Critical.ClockWickBudget

/-! The normalization error requires no separate velocity estimate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix


theorem PeelControl.transport (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
        ∀ {G : KineticMatrix}, matrixCube G (1/8) →
          PairSize G t (transportError r j t) (threshold N (r.logRadius 0) t) := by
  obtain ⟨C,hC,hp⟩ := projected_pair (scope:=scope) h hb d
  obtain ⟨D,_,hD,_,hu⟩ := cumulants (scope:=scope) h hb d
  filter_upwards [hp,hu,row_speeds hD,product_budget hC,h.variance_speed (scope:=scope) hb d,
    h.profile_uniform (scope:=scope) hb d,h.directional_length (scope:=scope) d]
    with N hp hu hs ha hf hq hh
  intro b hl hv r j hj t ht G hG
  subst N
  obtain ⟨c,hc,hn,_,hd⟩ := hh
  have he := hv.1.origin
  have hx := Ioo_subset_Icc_self ht
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj hx)
  obtain ⟨hc₁,hf₁,_⟩ := hu b rfl hv j hk t hy
  simp only [MeanPath.level,MeanPath.value,retained_field he r hj hx] at hc₁ hf₁
  have hq' := (hq b le_rfl hv r j hj t hx).1
  have hz : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity) hq'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs hc₁.2 hf₁.2 (hf b le_rfl hv r j hj t hx) hq' hn
    (by linarith only [hc])
  have hi := r.inputs he hj hx
  have hsta := r.stationary he d.moving hj hx
  obtain ⟨Q,hQ,hk',hQ'⟩ := he.reference j
  have hvalid : Valid r j := by
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk',matrixKinetic_eq_heat]
    have hm := he.bounded j (hk.trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  rw [loop_rate hi hsta hvalid ht hz] at h₂
  have hev (k) : edgeRate r j t (-k) = edgeRate r j t k := by
    simp only [edgeRate,Mass.multiplier,even_mode he hj hx,hQ']
    change 2*radiusTime t*freeHeatSymbol _ (matrixSymbol Q (-k))*_ =
      2*radiusTime t*freeHeatSymbol _ (matrixSymbol Q k)*_
    rw [symbol_even]
  have hdir (i l) : |edgeRate r j t (direction i l) - edgeRate r j t 0| ≤
      radiusTime t*tiny b.p.i.length^237 := by
    rw [Mean.baseline_eq (supply P) hi] at h₃
    exact (Pin.edge_dir hQ hQ' h₃ i l ((hd b le_rfl hv r j hj t hx i l).trans h₄)).trans
      (mul_le_mul_of_nonneg_left h₅ (Mass.pos _).le)
  have he₁ := Pin.transport hi hsta hG hz (even_covariance he hj hx)
    (fun k => (Pin.edge_bound hi hsta k).trans h₁) h₂ hev hdir
    ((r.smooth_times hj hx).2.trans (b.p.r.unit _ (hk.trans_lt b.inside)))
  have he₂ := ha hq' (hp b rfl hv r j hj t hx)
  exact fun k => ⟨(he₁ k).1.trans he₂,fun i l => ((he₁ k).2 i l).trans he₂⟩

end Critical.Shield.Method

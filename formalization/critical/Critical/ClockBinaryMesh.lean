import Critical.ClockBinaryBudget

/-! Joint bounds for the two covariance jumps and their transport terms. -/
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


theorem PeelControl.diagonal_jumps (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, ∀ {G : KineticMatrix}, matrixCube G (1/8) →
        1/2 ≤ Real.sqrt G.det → ∀ k, let t := r.logRadius (j+1)
        |Diagonal.along r G k j t-Diagonal.along r G k (j+1) t| ≤ modeFee N := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.uniform_tensors (scope := scope) d le_rfl (by decide : 2 ≤ 3))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.kinetic_change (scope := scope) d)
  filter_upwards [h.profile_uniform (scope:=scope) hb d,eventually_ge_atTop A,
    eventually_ge_atTop D,eventually_ge_atTop (10000000000000:ℝ)] with N hp ha hd hn
  intro b hl hv r j hj G hG hg k t
  have he := hv.1.origin
  obtain ⟨h₁,h₂⟩ := hA _ (ha.trans hl) b rfl hv r j hj
  rw [show 512*(2-2) = 0 by decide,pow_zero] at h₁
  have hk := hD _ (hd.trans hl) b rfl hv r j hj
  have hh := Diagonal.jump (hn.trans hl) hG hg (hp b hl hv r _ hj.le _ (r.incoming hj)).1
    (hp b hl hv r _ hj _ (r.outgoing hj)).1 hk
    (r.inputs he hj.le (r.incoming hj)) (r.inputs he hj (r.outgoing hj))
    (r.stationary he d.moving hj.le (r.incoming hj)) (r.stationary he d.moving hj (r.outgoing hj))
    (real_field he hj.le (r.incoming hj)) (real_field he hj (r.outgoing hj)) h₁ h₂ k
  have hN : 0 < N := by linarith only [hn]
  have hm : modeFee b.p.i.length ≤ modeFee N := one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ hN.le hl _)
  exact hh.trans hm

theorem PeelControl.diagonal_transport (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
        ∀ {G : KineticMatrix}, matrixCube G (1/8) →
          ∀ k, |Diagonal.readAt G t k (Diagonal.transport r j t k)| ≤ (threshold N (r.logRadius 0) t) := by
  obtain ⟨C,hC,hp⟩ := projected_pair (scope:=scope) h hb d
  obtain ⟨D,_,hD,_,hu⟩ := cumulants (scope:=scope) h hb d
  filter_upwards [hp,hu,row_speeds hD,product_budget hC,h.variance_speed (scope:=scope) hb d,
    h.profile_uniform (scope:=scope) hb d,h.directional_length (scope:=scope) d]
    with N hp hu hs ha hf hq hh
  intro b hl hv r j hj t ht G hG k
  subst N
  obtain ⟨c,hc,hn,_,_⟩ := hh
  have he := hv.1.origin
  have hx := Ioo_subset_Icc_self ht
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj hx)
  obtain ⟨hc₁,hf₁,_⟩ := hu b rfl hv j hk t hy
  simp only [MeanPath.level,MeanPath.value,retained_field he r hj hx] at hc₁ hf₁
  have hq' := (hq b le_rfl hv r j hj t hx).1
  have hz : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity) hq'
  obtain ⟨h₁,h₂,_,_,_⟩ := hs hc₁.2 hf₁.2 (hf b le_rfl hv r j hj t hx) hq' hn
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
  have he₁ := Diagonal.transport_bound hi hsta hz (real_field he hj hx) hG
    (fun k => (Pin.edge_bound hi hsta k).trans h₁) h₂ k
  exact he₁.trans (ha hq' (hp b rfl hv r j hj t hx))

end Critical.Shield.Method

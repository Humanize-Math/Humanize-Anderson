import Critical.ClockLinearThermal

/-! The smallness needed for the perturbative homogeneous coefficient follows from the actual prefix. -/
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




private theorem linear_scale {C D F : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ {p c g : ℝ}, 0 < c → N = c^16 → 0 < p → p ≤ D/N → 1/2 ≤ g →
      tiny N ≤ 1/1000000000000 ∧ |p/g| ≤ tiny N^490 ∧ 2/c^12 ≤ tiny N^360 ∧
        2*(C/N+F*tiny N^505) ≤ tiny N^490 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins 1000000000000,tiny_margins (2*D),
    tiny_margins (2*C),tiny_margins (2*F)] with N hN h₁ h₂ h₃ h₄
  intro p c g hc hn hp hu hg
  have hh := zero_lt_one.trans_le hN
  have ht := tiny_pos hh
  have hs (n m : ℕ) (hn : n ≤ m) := pow_le_pow_of_le_one ht.le (tiny_small hN) hn
  have he : tiny N^384 = 1/c^12 := by
    rw [hn,tiny,← Real.rpow_natCast_mul hc.le,← Real.rpow_mul_natCast hc.le,
      one_div,← Real.rpow_natCast,← Real.rpow_neg hc.le]
    norm_num
  have hg' : 0 < g := by linarith only [hg]
  have h₀ : p/g ≤ 2*p := by
    rw [div_le_iff₀ hg']
    linarith only [mul_le_mul_of_nonneg_left hg hp.le]
  refine ⟨by linarith only [h₁],?_,?_,?_⟩
  · rw [abs_of_pos (div_pos hp hg')]
    rw [div_eq_mul_inv,← tiny_512 hh] at hu
    linarith only [h₀,hu,mul_le_mul_of_nonneg_right h₂ (pow_nonneg ht.le 490),
      mul_le_mul_of_nonneg_left (hs 491 512 (by decide)) hD,pow_nonneg ht.le 490]
  · rw [show 2/c^12 = 2*(1/c^12) by ring,← he]
    linarith only [hs 361 384 (by decide),mul_le_mul_of_nonneg_right h₁ (pow_nonneg ht.le 360),
      pow_nonneg ht.le 360]
  · rw [div_eq_mul_inv C,← tiny_512 hh]
    linarith only [mul_le_mul_of_nonneg_right h₃ (pow_nonneg ht.le 490),
      mul_le_mul_of_nonneg_right h₄ (pow_nonneg ht.le 490),
      mul_le_mul_of_nonneg_left (hs 491 512 (by decide)) hC,
      mul_le_mul_of_nonneg_left (hs 491 505 (by decide)) hF]

theorem PeelControl.linear_small (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
        ∀ {G : KineticMatrix}, matrixCube G (1/8) → 1/2 ≤ Real.sqrt G.det →
          Coefficient.Small r G j t (tiny N) := by
  obtain ⟨F,hF,hf⟩ := projected_first (scope:=scope) h hb d
  obtain ⟨C,_,hC,_,hu⟩ := cumulants (scope:=scope) h hb d
  let D := |rates.L| *(2*Real.pi)^2
  have hD : 0 ≤ D := by unfold D; positivity
  filter_upwards [hf,hu,row_speeds hC,linear_scale hC hD hF,h.variance_speed (scope:=scope) hb d,
    h.profile_uniform (scope:=scope) hb d,h.directional_length (scope:=scope) d,
    eventually_ge_atTop (1:ℝ)] with N hf hu hs ha hl hq hh hN
  intro b hlen hv r j hj t ht G hG hg
  subst N
  obtain ⟨c,hc,hn,_,hd⟩ := hh
  have he := hv.1.origin
  have hx := Ioo_subset_Icc_self ht
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj hx)
  obtain ⟨hc₁,hf₁,_⟩ := hu b rfl hv j hk t hy
  simp only [MeanPath.level,MeanPath.value,retained_field he r hj hx] at hc₁ hf₁
  obtain ⟨hq',hq''⟩ := hq b le_rfl hv r j hj t hx
  have hz : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity) hq'
  have hc' : 0 < c := by linarith only [hc]
  have h₂ := (hs hc₁.2 hf₁.2 (hl b le_rfl hv r j hj t hx) hq' hn hc').2.1
  have hi := r.inputs he hj hx
  have hsta := r.stationary he d.moving hj hx
  obtain ⟨Q,hQ,hk',hQ'⟩ := he.reference j
  have hvalid : Valid r j := by
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk',matrixKinetic_eq_heat]
    have hm := he.bounded j (hk.trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  rw [loop_rate hi hsta hvalid ht hz] at h₂
  obtain ⟨hx₀,hb₀,hd₀,h₁⟩ := ha hc' hn hz hq'' hg
  have htiny := tiny_pos b.p.i.length_pos
  exact ⟨hG,htiny,hx₀,hb₀,
    fun i l => (shift_size (even_mode he hj hx) (hd b le_rfl hv r j hj t hx) i l).trans hd₀,
    fun k => (Pin.edge_bound hi hsta k).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hc₁.2 (hf b rfl hv r j hj t hx)) zero_le_two).trans h₁),
    h₂.trans (pow_le_pow_of_le_one htiny.le (tiny_small hN) (by decide))⟩

end Critical.Shield.Method

import Critical.AnnulusFreeGradientSingle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance physicalColumnsSinglesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


theorem single_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 → ∀ {κ : ℝ}, 0 < κ → κ ≤ b →
        ∀ {z}, h.UnweightedRows (h.contact hk ht) k (Real.exp t) (N^(inputPower θ n)) z →
          h.SingleRows (h.contact hk ht) k n κ (Real.exp t) N θ z := by
  obtain ⟨b₁,C₁,hb₁,_,hw⟩ := radial_columns Ω q
  obtain ⟨b₂,C₂,hb₂,_,hw'⟩ := radial_sensors W φ m B hp
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 hw'
  refine ⟨min b₁ b₂/64,by positivity,?_⟩
  intro θ hθ hu n
  filter_upwards [eventually_ge_atTop A₀,input_allowance hθ hu n C₁,input_allowance hθ hu n C₂]
    with N hn hn₁ hn₂ A hNA s w h₀ k hk t ht hl hπ κ hκ hb z hz
  obtain ⟨hs,hx⟩ := hz
  have hb' : 64*κ ≤ min b₁ b₂ := by linarith
  let Z := N^(inputPower θ n)
  have hZ : 0 < Z := hn₁.1
  refine ⟨?_,?_⟩
  · intro j hj hlt x l
    let r := Real.sqrt (s.grid.t (j+1))
    have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
    have hg := hA A (hn.trans hNA) h₀ hj ((show 14*(2*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_right _ _))) z x l
    have hu := hs j hj hlt x l
    have he : r^4 = (r^2)^2 := by ring
    change ScaledSixteenth _ x 0 r (Z*r^4) at hu
    rw [he] at hu
    have hd := ScaledSixteenth.interpolate hr (le_refl (14*(2*κ))) hZ
      (sq_pos_of_pos hr) hu hg hn₂.2.2.2.1
    rw [← he] at hd
    exact hd
  · intro x
    let a := h₀.contact hk ht
    have ht₀ := a.positive
    have ht' : 0 < a.S / 16 := by positivity
    have hle : a.S/32 ≤ a.S/16 := by linarith only [ht₀]
    have h₁ := hw h₀ hk ht hl hπ ht' hle (le_refl _) ((show 14*(4*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    have h₂ := hw h₀ hk ht hl hπ ht' hle (le_refl _) ((show 16*κ ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    refine ⟨?_,(hx x).mono (Real.exp_pos _) hZ.le hn₁.2.1,h₂.trans hn₁.2.2.1⟩
    have h := ScaledSixteenth.interpolate (u:=column a z ht' x) (x:=x) (C:=C₁) (Real.exp_pos t) (le_refl (14*(4*κ))) hZ
      zero_lt_one (by simpa only [one_pow,mul_one] using hx x)
      (by simpa only [mul_one] using h₁) hn₁.2.2.2.2
    simpa only [one_pow,mul_one] using h

end Gauge.Room
end Critical.Shield.Method.Vary

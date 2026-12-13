import Next.Inverse.areaC_radius_partial_invertible

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
set_option maxHeartbeats 2000000

theorem areaB_local_inverse (z : ℝ × ℝ) (hz : U z)
    (R : ℝ) (hR : 0 < R) (harea : areaB z.1 R = z.2) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ w in 𝓝 z, U w ∧ 0 < g w ∧ areaB w.1 (g w) = w.2 ∧
        g w = RB w.1 w.2 := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun w => areaB w.1.1 w.2 - w.1.2
  let u : (ℝ × ℝ) × ℝ := (z, R)
  have hzR : Upos (z.1, R) := ⟨hz.1, hR⟩
  have hareaWithin := (ContractCheck.C213 areaB (by simp)) (z.1, R) hzR
  have hareaAt : ContDiffAt ℝ ∞ (Function.uncurry areaB) (z.1, R) :=
    hareaWithin.contDiffAt ((ContractCheck.C212).2.mem_nhds hzR)
  have hproj : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) u := by
    fun_prop
  have hfa : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => areaB w.1.1 w.2) u := by
    simpa [Function.comp_def] using hareaAt.comp u hproj
  have hfv : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) u := by
    fun_prop
  have hf : ContDiffAt ℝ ∞ f u := by
    exact hfa.sub hfv
  have hinv := areaB_radius_partial_invertible z.1 z.2 R hz.1 hR
  let g := hf.implicitFunction (by norm_num) hinv
  have hg : ContDiffAt ℝ ∞ g z :=
    hf.contDiffAt_implicitFunction (by norm_num) hinv
  have hgself := hf.implicitFunction_apply_self (by norm_num) hinv
  have hsolve := hf.eventually_apply_implicitFunction (by norm_num) hinv
  have hdom : ∀ᶠ w in 𝓝 z, U w := (ContractCheck.C212).1.mem_nhds hz
  have hgself' : g z = R := by simpa [g, u] using hgself
  have hpos : ∀ᶠ w in 𝓝 z, 0 < g w := by
    have hgz : 0 < g z := by rw [hgself']; exact hR
    have hpre := hg.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgz)
    filter_upwards [hpre] with w hw
    exact hw
  refine ⟨g, hg, ?_⟩
  filter_upwards [hdom, hpos, hsolve] with w hwU hwg hws
  have hareaW : areaB w.1 (g w) = w.2 := by
    have hzero : areaB w.1 (g w) - w.2 = 0 := by
      simpa [f, u, harea] using hws
    linarith
  have hspec := (ContractCheck.C157 w.1 hwU.1).1 w.2 hwU.2.le
  have hcanonPos : 0 < RB w.1 w.2 :=
    (ContractCheck.C157 w.1 hwU.1).2.2.2.2.1 w.2 hwU.2
  have hbij := (ContractCheck.C153 w.1 hwU.1).2.2.1
  have hcanon : RB w.1 w.2 = g w :=
    hbij.injOn (mem_Ioi.mpr hcanonPos) (mem_Ioi.mpr hwg)
      (hspec.2.trans hareaW.symm)
  exact ⟨hwU, hwg, hareaW, hcanon.symm⟩

end BallDensity
end

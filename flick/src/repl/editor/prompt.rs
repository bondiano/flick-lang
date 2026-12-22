//! Terminal prompt shared by local and connected sessions.

use std::borrow::Cow;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use reedline::{
    Color, Prompt, PromptEditMode, PromptHistorySearch, PromptHistorySearchStatus, PromptViMode,
};

/// Prompt rendering `flick> ` (or `flick[Mod]> `, `flick[redef]> `), continuation `.. `, and Vi indicators.
pub struct FlickPrompt {
    color: bool,
    pub(super) active_module: Arc<Mutex<Option<String>>>,
    pub(super) redef_active: Arc<AtomicBool>,
    /// The backend and how long the last phrase took, shown on the right.
    pub last_run: Option<String>,
}

impl FlickPrompt {
    #[cfg(test)]
    pub fn with_module_slot(color: bool, active_module: Arc<Mutex<Option<String>>>) -> Self {
        Self::with_slots(color, active_module, Arc::new(AtomicBool::new(false)))
    }

    pub fn with_slots(
        color: bool,
        active_module: Arc<Mutex<Option<String>>>,
        redef_active: Arc<AtomicBool>,
    ) -> Self {
        Self {
            color,
            active_module,
            redef_active,
            last_run: None,
        }
    }
}

impl Prompt for FlickPrompt {
    fn render_prompt_left(&self) -> Cow<'_, str> {
        let redef = self.redef_active.load(Ordering::Acquire);
        let module = self.active_module.lock().ok().and_then(|g| g.clone());
        match (module, redef) {
            (Some(m), true) => Cow::Owned(format!("flick[{m}|redef]")),
            (Some(m), false) => Cow::Owned(format!("flick[{m}]")),
            (None, true) => Cow::Borrowed("flick[redef]"),
            (None, false) => Cow::Borrowed("flick"),
        }
    }

    fn render_prompt_right(&self) -> Cow<'_, str> {
        Cow::Borrowed(self.last_run.as_deref().unwrap_or(""))
    }

    fn render_prompt_indicator(&self, edit_mode: PromptEditMode) -> Cow<'_, str> {
        match edit_mode {
            PromptEditMode::Vi(PromptViMode::Normal) => Cow::Borrowed("[N]> "),
            PromptEditMode::Vi(PromptViMode::Visual) => Cow::Borrowed("[V]> "),
            PromptEditMode::Vi(PromptViMode::Insert) => Cow::Borrowed("[I]> "),
            PromptEditMode::Default
            | PromptEditMode::Emacs
            | PromptEditMode::Helix(_)
            | PromptEditMode::Custom(_) => Cow::Borrowed("> "),
        }
    }

    fn render_prompt_multiline_indicator(&self) -> Cow<'_, str> {
        Cow::Borrowed(".. ")
    }

    fn render_prompt_history_search_indicator(
        &self,
        history_search: PromptHistorySearch,
    ) -> Cow<'_, str> {
        let prefix = match history_search.status {
            PromptHistorySearchStatus::Passing => "reverse-i-search",
            PromptHistorySearchStatus::Failing => "failed reverse-i-search",
        };
        Cow::Owned(format!("({prefix}: {}) ", history_search.term))
    }

    fn get_prompt_color(&self) -> Color {
        if self.color {
            Color::Cyan
        } else {
            Color::Default
        }
    }

    fn get_prompt_multiline_color(&self) -> Color {
        if self.color {
            Color::DarkGray
        } else {
            Color::Default
        }
    }

    fn get_indicator_color(&self) -> Color {
        if self.color {
            Color::LightCyan
        } else {
            Color::Default
        }
    }

    fn get_prompt_right_color(&self) -> Color {
        if self.color {
            Color::DarkGray
        } else {
            Color::Default
        }
    }
}
